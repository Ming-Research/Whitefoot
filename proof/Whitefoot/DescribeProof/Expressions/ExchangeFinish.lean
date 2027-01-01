module

public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.ExchangeEdit
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.Held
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

/-- A successful resolution supplies an actual path type. The write
typing rule equates it to the type of the left name, retained across
the first edit. No inhabitedness of the output predicate is needed. -/
theorem exchange_target_type {σ : StateSetting} {e : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} (p : ExchangeOrigin.Pending e mid out)
    (laws : StateLaws σ) (wf : e.read.WellFormed = true) (formed : e.read.actsFormed [e.put] = true)
    (known : e.last.WritesTyped p.cut.st) {z : SValuation} (hz : out z)
    (d : ExchangeOrigin.Destination p.cut.st mid z e.ref e.right.path e.q) :
    ((p.cut.st.tyOf (p.cut.st.canon e.ref)).bind σ.referent).bind (pathTy σ · e.right.path) = some e.ty := by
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
  have actual : ((p.cut.st.tyOf (p.cut.st.canon e.ref)).bind σ.referent).bind
      (pathTy σ · e.right.path) = some u := by
    rw [refer, Option.bind_some]
    exact (ValueActs.pathTy_canonical p.cut.st.canon e.right.path ty).symm.trans path
  exact actual.trans ((known u actual).symm.trans left)

/-- Retain both singleton reads and the first write, including their known
outputs. The second write uses the saved left name across the first edit.
Only the resolution and storage paths are required at the intermediate
arrival. The unit act leaves the resulting history unchanged. -/
theorem exchange_finish {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} (laws : StateLaws (R.setting src))
    (writes : WritesTake R src env start m prior) (ready : Ready m s f) (found : m.strand? s = some strand)
    (e : ExchangeOrigin.Site (R.setting src)) {input left right : SValuation → Prop}
    (i : ActsTaken (R.setting src) e.start [e.i] e.atReads e.atReads input left)
    (j : ActsTaken (R.setting src) (e.start.perform e.i) [e.j] e.atReads e.atReads left right)
    (both : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v → ExchangeOrigin.Captured e v)
    (typed : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      ValueTyped e.read v (e.name ++ " operand 0"))
    (rightTyped : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      ValueTyped e.read v (e.name ++ " operand 1"))
    (wf : e.read.WellFormed = true)
    (formed : e.read.actsFormed [e.put, e.last, .lit e.name .unit e.unitTy] = true)
    (unit : typedHeld (R.setting src) (.owned .unit) e.unitTy = true)
    (readHistory : ValidOn m s f.readAct e.records e.readEvents e.start e.atReads e.read e.atReads)
    (edge : InRow R src m prior s f (e.records ++ e.readEvents)
      [e.put, e.last, .lit e.name .unit e.unitTy] e.read e.atReads right)
    (firstTyped : e.put.WritesTyped e.read)
    {u middle : Store}
    (firstMade : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (e.records ++ e.readEvents) e.p (some (.owned e.y)) u)
    (firstKept : KeepsReferences (e.read.perform e.put) f.readAct u middle)
    (one : e.atReads.store.put e.p (some (.owned e.y)) = some middle)
    (known : e.last.WritesTyped (e.read.perform e.put))
    (resolve : ∀ mid out, ActsTaken (R.setting src) e.read [e.put] e.atReads mid right out →
      mid.store = middle → mid.place = e.atReads.place →
      InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
        [e.last, .lit e.name .unit e.unitTy] (e.read.perform e.put) mid out →
      ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      evalAll (R.setting src) z e.read = evalAll (R.setting src) v e.read →
      z.place = v.place → z.took = v.took →
      ∀ root old ty base path, Writes.Wrote e.read (e.read.perform e.put) e.atReads z root old ty base e.p path
        (some (.owned e.y)) → ExchangeOrigin.Resolved e (e.read.perform e.put) mid z)
    {t store : Store}
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y))) e.q (some (.owned e.x)) t)
    (kept : KeepsReferences ((e.read.perform e.put).perform e.last) f.readAct t store)
    (put : middle.put e.q (some (.owned e.x)) = some store) :
    let acts := [e.i, e.j, e.put, e.last, Act.lit e.name .unit e.unitTy]
    let events := e.readEvents ++ (changeRecords e.p (some (.owned e.y)) ++ changeRecords e.q (some (.owned e.x)))
    ∃ b final, ActsTaken.Edge (R.setting src) e.start acts e.atReads b input final ∧
      b.store = store ∧ b.place = e.atReads.place ∧
      ValidOn m s f.readAct e.records events e.start e.atReads (e.start.applyAll acts) b ∧
      ∀ z, final z → contentIn (evalAll (R.setting src) z (e.start.applyAll acts))
        ((e.start.applyAll acts).canon e.name) = some (.owned .unit) ∧
        TypeHolds (e.start.applyAll acts) e.name (.owned .unit) := by
  have writtenLeft : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      WrittenAt e.read v e.atReads e.p (some (.owned e.y)) e.put ∧ WriteStands e.read v e.atReads e.put :=
    fun v hv cv => FormsProof.writing_written e.writeLeft (both v hv cv).leftPlace
      ⟨(both v hv cv).right, rightTyped v hv cv⟩
  obtain ⟨mid, out, first, same, placed, firstHistory, next⟩ :=
    exchange_write writes ready found edge firstTyped writtenLeft firstMade firstKept one
  have edit := one.trans (congrArg some same.symm)
  have row : InRow R src m prior s f (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y)))
      [e.last] (e.read.perform e.put) mid out :=
    ⟨onEdge_first (xs := [e.last]) (ys := [.lit e.name .unit e.unitTy]) next.1, next.2⟩
  let p : ExchangeOrigin.Pending e mid out :=
    ⟨input, left, right, .of_one i, .of_one j, both, .of_one first, edit, placed⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  have resolved : ∀ z, out z → CoversUnder (R.setting src) (e.read.perform e.put) mid z →
      ExchangeOrigin.Resolved e (e.read.perform e.put) mid z := by
    intro z hz cv
    obtain ⟨v, hv, before, memo, place, took, root, _, old, ty, base, path, change⟩ :=
      exchange_wrote laws wf e.writeLeft formed.1 first placed edit (fun w hw cw => (writtenLeft w hw cw).1) hz cv
    exact resolve mid out first same placed next z hz cv v hv before memo place took root old ty base path change
  have single : e.read.actsFormed [e.put] = true := Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
  have saved := FormsProof.valued_kept laws first wf single
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft))
    (x := e.name ++ " operand 0") (h := .owned e.x)
    (fun v hv cv => ⟨(both v hv cv).left, typed v hv cv⟩)
  obtain ⟨b, after, finish, stored, place, valid, _⟩ :=
    writes.finish s f strand ready found e mid out p _ row known
      (fun z hz cv => exchange_target_type p laws wf single known hz (resolved z hz cv).destination)
      resolved saved t store made kept (by rw [same]; exact put)
  let st := (e.read.perform e.put).perform e.last
  have well : st.WellFormed = true := FormsProof.acts_wellFormed laws (acts := [e.put, e.last]) wf
    (by simp only [State.actsFormed, Bool.and_true]; exact Bool.and_eq_true_iff.mpr ⟨formed.1, formed.2.1⟩)
  obtain ⟨returns, value⟩ := named_after (prior := after) fun z _ _ =>
    lit_named laws well formed.2.2 unit b z
  have silent : ValidOn m s f.readAct _ [] st b (st.perform (.lit e.name .unit e.unitTy)) b :=
    validOn_reads (fun _ mem => by cases mem) valid.1 (addValue_roots st e.name (.lit .unit) e.unitTy) rfl
  have history := validOn_after valid silent
  rw [List.append_nil] at history
  have reads : ActsTaken.At (.plain e.start e.atReads input) [e.i, e.j, e.put] p.cut :=
    ⟨[.act e.i, .act e.j, .act e.put], rfl, p.prefix_run⟩
  have written : ActsTaken.At p.cut [e.last] (.plain st b after) := ⟨[.finish e], rfl, finish⟩
  exact ⟨b, _, reads.append (written.append (ActsTaken.At.ordinary returns)), stored,
    place.trans placed, validOn_after readHistory (validOn_after firstHistory history), value⟩

end Kernel.DescribeProof
