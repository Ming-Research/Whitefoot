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
    ∀ {Ty : Type} (n : Node Ty), ctl.waitingBinder n = none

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
def BindingRows (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (strand : Strand SourcePt) : Prop :=
  ∀ (name : String) (p : Place) (keys : List Place) (next : Row SourcePt) (u : Store) (acc : List RowEvent),
    BindingEnd next →
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct name) (.ref p keys) next) u acc →
    DescribeProof.BoundBorrow u p keys ∨ ∀ Post Site, Does strand.reach Post Site
      (.write (Place.binding f.readAct name) (.ref p keys) next) u acc

theorem binding_rows {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
    {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = []) :
    BindingRows R src m f strand := by
  intro name p keys next u acc ending path
  rw [Others.read_ready h free reach ready] at path ⊢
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
  rcases ending with rfl | ⟨ctl, rfl, ordinary⟩
  · right
    intro Post Site
    unfold Does
    rw [change.runs acc]
    exact does_outside (fun owner => (normalExit_apart owner).elim)
  left
  letI := R.bodyTypes src
  obtain ⟨owned, run⟩ := row_runs h free reach ready found
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  have result : (w.realized src env start received).result m strand f =
      .ok t (acc ++ RowEvent.ofWrite a dst value) ctl :=
    (CutRow.path_runs (RowPrefix.step path change)).trans rfl
  obtain ⟨fn, j, b, node, input, out, at_⟩ := SharesKept.at_of owned run result
  let d := SharesKept.contextOf owned (Others.owned_reached h free reach).2 run stack result at_
  let x : RowAccess d.toRowRun := ⟨_, u, acc, a, _, _, t, path, change, rfl⟩
  have record : RowEvent.refBind (.binding d.f.act name) [p] value.support ∈ x.added :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine .atWrite d.toRowContext (RowShape.endShaped d) x name rfl ?_ record
  rcases d.toRowRun.source_records.2 x _ _ _ record with atomic | ⟨pre, e, post, i, z, split, slot, eq, _⟩
  · obtain ⟨_, _, _, last, _⟩ := atomicBindMatches_root atomic
    have only := d.toRowRun.atomic_only (Ev.mem_of_getLast? last)
    obtain ⟨_, waits, _⟩ := atomic_control (node := node) at_.control only
    rw [ordinary] at waits
    cases waits
  · obtain rfl := (Root.binding.inj eq).2
    exact List.mem_flatMap.mpr ⟨e, by rw [split]; simp, List.mem_of_getElem? slot⟩

/-- Applying the expression lemma needs existence only when its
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
  by_cases missing : ∃ t events p keys, Walks (Q := SourcePt) strand.reach u
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) (.gives t events (.ref p keys)) ∧
      ¬ DescribeProof.BoundBorrow t p keys
  · obtain ⟨t, events, p, keys, walk, absent⟩ := missing
    obtain ⟨fin, other, passes⟩ := ends_expr (P := SourcePt) (r := strand.reach)
      (R.params src) (R.source src) f.readAct rd.names fuel e u
    obtain rfl := other.unique walk
    have cut := prefix_after path (passes (fun h => .write (Place.binding f.readAct name) h next))
    refine does_walk walk ?_ (fun _ eq => nomatch eq)
    intro _ _ _ eq
    cases eq
    exact ((bindings name p keys next t _ ending cut).resolve_left absent) Post Site
  · apply use
    exact bound_in_row fun _ t events p keys walk =>
      Classical.byContradiction fun no => missing ⟨t, events, p, keys, walk, no⟩

end Kernel.FormsProof
