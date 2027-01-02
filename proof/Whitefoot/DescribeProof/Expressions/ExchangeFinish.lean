module

public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.ExchangeMark
public import Whitefoot.DescribeProof.Expressions.ExchangeTransfer
public import Whitefoot.DescribeProof.Expressions.FoundBefore
public import Whitefoot.DescribeProof.Expressions.ExchangeRecords
public import Whitefoot.DescribeProof.Expressions.ExchangeReads
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.StaysFound
public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.HeldReferences.CapturedPaths
public import Whitefoot.ExchangeDestination
public import Whitefoot.StateProof.Values

/-! # The two reads, crossed writes and unit of an indirect exchange [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof
open Kernel.DescribeProof.Formed (writing_rootless rootless_one)

/-- Each read precedes both writes, including when the places coincide. -/
def _root_.Kernel.ExchangeOrigin.Site.readEvents {σ : StateSetting} (e : ExchangeOrigin.Site σ) :
    List RowEvent :=
  [.access { kind := .read, place := e.p } none, .access { kind := .read, place := e.q } none]

/-- The first put preserves the entry and placement used to recover
formal captures. Extract this from the actual step at a covered input. -/
theorem exchange_same {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ}
    {l : PlaceAt} {right fst : String} {act : Act σ} {v : SValuation}
    (written : l.writing right fst = some act) (step : ActTaken σ st v a b act) :
    a.sameBut b := by
  cases via : l.through with
  | some ref =>
    simp only [PlaceAt.writing, via, Option.some.injEq] at written
    subst act
    obtain ⟨_, _, _, _, _, _, _, _, _, _, same, _⟩ := step
    exact same
  | none =>
    simp only [PlaceAt.writing, via] at written
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 written
    obtain ⟨_, _, _, _, _, _, same, _⟩ := step
    exact same

/-- A successful resolution supplies an actual path type. The write
typing rule equates it to the type of the left name, retained across
the first edit. No inhabitedness of the output predicate is needed. -/
theorem exchange_target_type {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} (p : ExchangeOrigin.Pending e mid out)
    (laws : StateLaws σ) (wf : e.read.WellFormed = true) (formed : e.read.actsFormed [e.put] = true)
    (known : e.last.WritesTyped e.written) {z : SValuation} (hz : out z)
    (d : ExchangeOrigin.Destination e.written mid z e.ref e.right.path e.q) :
    ((e.written.tyOf (e.written.canon e.ref)).bind σ.referent).bind (pathTy σ · e.right.path) = some e.ty := by
  obtain ⟨v, _, _, _, captured, _⟩ := p.before hz
  have left := FormsProof.type_kept laws wf formed
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft)) captured.leftType
  obtain ⟨t, _, address⟩ := d.address
  unfold throughPlace at address
  dsimp only at address
  obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨ty, refer, address⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨_, selected, _⟩ := Option.bind_eq_some_iff.1 address
  obtain ⟨u, path⟩ := selected_path_type selected
  have actual : ((e.written.tyOf (e.written.canon e.ref)).bind σ.referent).bind
      (pathTy σ · e.right.path) = some u := by
    rw [refer, Option.bind_some]
    exact (ValueActs.pathTy_canonical e.written.canon e.right.path ty).symm.trans path
  exact actual.trans ((known u actual).symm.trans left)

/-- Take the first write into the arrival that saves the version of each binding whose
reference it spares. -/
theorem exchange_marked {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} (writes : WritesTake R src env start m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (e : ExchangeOrigin.Site (R.setting src))
    {unit : Act (R.setting src)} {right : SValuation → Prop} {acc : List RowEvent}
    (edge : InRow R src m prior s f acc [e.put, e.last, unit] e.read e.atReads right)
    (typed : e.put.WritesTyped e.read)
    (both : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v → ExchangeOrigin.Captured e v)
    (saved : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      ValueTyped e.read v (e.name ++ " operand 1")) {u middle : Store}
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc e.p (some (.owned e.y)) u)
    (kept : KeepsReferences (e.read.perform e.put) f.readAct u middle)
    (one : e.atReads.store.put e.p (some (.owned e.y)) = some middle) :
    ∃ mid out, let b := markedAt e.read e.atReads e.p mid
      ActsTaken (R.setting src) e.read [e.put] e.atReads b right out ∧ b.store = middle ∧ b.place = e.atReads.place ∧
      ValidOn m s f.readAct acc (changeRecords e.p (some (.owned e.y))) e.read e.atReads (e.read.perform e.put) b ∧
      InRow R src m prior s f (acc ++ changeRecords e.p (some (.owned e.y))) [e.last, unit]
        (e.read.perform e.put) b out := by
  have written : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      WrittenAt e.read v e.atReads e.p (some (.owned e.y)) e.put ∧ WriteStands e.read v e.atReads e.put :=
    fun v hv cv => FormsProof.writing_written e.writeLeft (both v hv cv).leftPlace ⟨(both v hv cv).right, saved v hv cv⟩
  obtain ⟨mid, _, first, same, placed, history, next⟩ :=
    exchange_write writes ready found edge typed written made kept one
  obtain ⟨out, marked⟩ := marked_run e.writeLeft first (e.ordinary_put both) fun w hw cw => (written w hw cw).1
  have on : OnEdge R src m prior s f ([e.put] ++ [e.last, unit]) e.read e.atReads right := edge.1
  refine ⟨mid, out, marked, same, placed, history, onEdge_after on marked, next.2.1, ?_⟩
  intro w hw cw x
  obtain ⟨⟨v, hv, cv⟩, _⟩ := FormsProof.acts_back marked ⟨w, hw, cw⟩
  have at_ := edge.2.2 v hv cv x
  rw [← placed] at at_
  exact at_

/-- Retain both singleton reads and the first write, including their known
outputs. The second write uses the saved left name across the first edit.
The destination must still resolve in the intermediate store, at the arrival that
saves what the first write spared. The unit act leaves the resulting history unchanged. -/
theorem exchange_finish {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (writes : WritesTake R src env start m prior) (ready : Ready m s f) (found : m.strand? s = some strand)
    (e : ExchangeOrigin.Site (R.setting src)) {input : SValuation → Prop}
    (strandReach : e.reach = strand.reach)
    (sourceRow : e.row = Code.rowAt (R.code src) f.point f.act) (initial : e.initial = m.store)
    (ordinary : (R.code src).preparationNames f.point = none)
    (startRow : InRow R src m prior s f e.records
      [e.i, e.j, e.put, e.last, .lit e.name .unit e.unitTy] e.start e.atReads input)
    (well : e.start.WellFormed = true)
    (allFormed : e.start.actsFormed [e.i, e.j, e.put, e.last, .lit e.name .unit e.unitTy] = true)
    (runs : FormsProof.RunsListed (R.setting src) e.start)
    (readLeft : ∀ v, input v → CoversUnder (R.setting src) e.start e.atReads v →
      e.left.Is e.start e.atReads v e.p ∧ e.right.Is e.start e.atReads v e.q ∧
        FormsProof.ReadsAt e.start e.atReads v e.left e.p e.x)
    (readRight : ∀ out, InRow R src m prior s f (e.records ++ [.access { kind := .read, place := e.p } none])
        [e.j, e.put, e.last, .lit e.name .unit e.unitTy] (e.start.perform e.i) e.atReads out →
      ∀ z, out z → CoversUnder (R.setting src) (e.start.perform e.i) e.atReads z →
        e.right.Is (e.start.perform e.i) e.atReads z e.q →
        FormsProof.ReadsAt (e.start.perform e.i) e.atReads z e.right e.q e.y)
    (leftType : e.read.tyOf (e.read.canon (e.name ++ " operand 0")) = some e.ty)
    (rightType : e.read.tyOf (e.read.canon (e.name ++ " operand 1")) = some e.ty)
    (unit : typedHeld (R.setting src) (.owned .unit) e.unitTy = true)
    (firstTyped : e.put.WritesTyped e.read)
    {middle store : Store}
    (one : e.atReads.store.put e.p (some (.owned e.y)) = some middle)
    (known : e.last.WritesTyped (e.read.perform e.put))
    (resolve : ∀ right, ActsTaken (R.setting src) e.start [e.i, e.j] e.atReads e.atReads input right →
      Saved e.read e.atReads right (e.name ++ " operand 0") (.owned e.x) →
      Saved e.read e.atReads right (e.name ++ " operand 1") (.owned e.y) →
      (∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
        e.left.Is e.read e.atReads v e.p ∧ e.right.Is e.read e.atReads v e.q) →
      ∀ mid out, ActsTaken (R.setting src) e.read [e.put] e.atReads mid right out →
      mid.store = middle → mid.place = e.atReads.place →
      InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
        [e.last, .lit e.name .unit e.unitTy] (e.read.perform e.put) mid out →
      ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      evalAll (R.setting src) z e.read = evalAll (R.setting src) v e.read →
      z.place = v.place → z.took = v.took →
      ∀ root old ty base path, Writes.Wrote e.read (e.read.perform e.put) e.atReads z root old ty base e.p path
        (some (.owned e.y)) → ExchangeOrigin.Resolved (e.read.perform e.put)
          (markedAt e.read e.atReads e.p mid) z e.ref e.right.path e.q)
    (put : middle.put e.q (some (.owned e.x)) = some store) :
    let acts := [e.i, e.j, e.put, e.last, Act.lit e.name .unit e.unitTy]
    let events := e.readEvents ++ (changeRecords e.p (some (.owned e.y)) ++ changeRecords e.q (some (.owned e.x)))
    ∃ b final, ActsTaken (R.setting src) e.start acts e.atReads b input final ∧
      b.store = store ∧ b.place = e.atReads.place ∧
      (∃ last, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store e.next last
        (e.records ++ events)) ∧
      ValidOn m s f.readAct e.records events e.start e.atReads (e.start.applyAll acts) b ∧
      ∀ z, final z → contentIn (evalAll (R.setting src) z (e.start.applyAll acts))
        ((e.start.applyAll acts).canon e.name) = some (.owned .unit) ∧
        TypeHolds (e.start.applyAll acts) e.name (.owned .unit) := by
  have laws := h.laws
  change e.start.actsFormed ([e.i, e.j] ++ [e.put, e.last, .lit e.name .unit e.unitTy]) = true at allFormed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at allFormed
  have wf : e.read.WellFormed = true := FormsProof.acts_wellFormed laws well allFormed.1
  have formed : e.read.actsFormed [e.put, e.last, .lit e.name .unit e.unitTy] = true := allFormed.2
  obtain ⟨left, right, i, j, sx, sy, readHistory, edge, named⟩ :=
    exchange_saved laws well allFormed.1 startRow e.readLeft e.readRight e.oldLeft e.oldRight runs readLeft readRight
  have second := resolve right (i.append j) sx sy named
  have path := e.stands
  rw [strandReach, sourceRow, initial] at path
  have actual : RowAt R src m s f strand False (.exchange e.p e.q e.next) e.records e.start e.atReads :=
    ⟨⟨e.machine, path, e.agrees, False.elim⟩, startRow.2.1, ordinary⟩
  obtain ⟨_, t, firstMade, firstKept, made, kept, done⟩ :=
    exchange_records h free reach ready found (by rw [← strandReach]; exact e.plain) actual e.oldLeft e.oldRight one put
  have both : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v → ExchangeOrigin.Captured e v :=
    fun v hv cv => ⟨(named v hv cv).1, (named v hv cv).2, leftType, rightType, (sx v hv cv).1, (sy v hv cv).1⟩
  obtain ⟨mid0, out, first, same, placed, firstHistory, next⟩ :=
    exchange_marked writes ready found e edge firstTyped both (fun v hv cv => (sy v hv cv).2) firstMade (firstKept _) one
  let mid := markedAt e.read e.atReads e.p mid0
  have edit := one.trans (congrArg some same.symm)
  have row : InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
      [e.last] (e.read.perform e.put) mid out :=
    ⟨onEdge_first (xs := [e.last]) (ys := [.lit e.name .unit e.unitTy]) next.1, next.2⟩
  let p : ExchangeOrigin.Pending e mid out :=
    ⟨input, left, right, .of_one i, .of_one j, both, .of_one first, edit, placed⟩
  have writtenLeft : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      WrittenAt e.read v e.atReads e.p (some (.owned e.y)) e.put :=
    fun v hv cv => (FormsProof.writing_written e.writeLeft (both v hv cv).leftPlace (sy v hv cv)).1
  simp only [State.actsFormed, Bool.and_true] at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  have resolved : ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ExchangeOrigin.Resolved (e.read.perform e.put) mid z e.ref e.right.path e.q := by
    intro z hz cv
    obtain ⟨v, hv, before, memo, place, took, root, _, old, ty, base, path, change⟩ :=
      exchange_wrote laws wf e.writeLeft formed.1 first placed edit writtenLeft hz cv
    exact second mid out first same placed next z hz cv v hv before memo place took root old ty base path change
  have single : e.read.actsFormed [e.put] = true := Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
  have saved := FormsProof.valued_kept laws first wf single
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft))
    (x := e.name ++ " operand 0") (h := .owned e.x)
    sx
  obtain ⟨b, after, finish, stored, place, valid⟩ :=
    writes.finish s f strand ready found e mid out p _ row known
      (fun z hz cv => exchange_target_type p laws wf single known hz (resolved z hz cv).destination)
      resolved saved t store made (kept _) (by rw [show mid.store = middle from same]; exact put)
  let st := (e.read.perform e.put).perform e.last
  have well : st.WellFormed = true := FormsProof.acts_wellFormed laws (acts := [e.put, e.last]) wf
    (by simp only [State.actsFormed, Bool.and_true]; exact Bool.and_eq_true_iff.mpr ⟨formed.1, formed.2.1⟩)
  obtain ⟨returns, value⟩ := named_after (prior := after) fun z _ _ =>
    lit_named laws well formed.2.2 unit b z
  have silent : ValidOn m s f.readAct _ [] st b (st.perform (.lit e.name .unit e.unitTy)) b :=
    validOn_reads (fun _ mem => by cases mem) valid.1 (addValue_roots st e.name (.lit .unit) e.unitTy) rfl
  have history := validOn_after valid silent
  rw [List.append_nil] at history
  refine ⟨b, _, (p.pair_run finish).append returns, stored,
    place.trans placed, ⟨t, ?_⟩, validOn_after readHistory (validOn_after firstHistory history), value⟩
  simpa only [ExchangeOrigin.Site.readEvents, List.append_assoc] using done

end Kernel.DescribeProof
