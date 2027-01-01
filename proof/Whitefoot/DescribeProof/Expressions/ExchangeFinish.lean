module

public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.ExchangeDestination

/-! # The two reads, crossed writes and unit of an indirect exchange [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof
open Kernel.DescribeProof.Formed (writing_rootless rootless_one)

/-- Each read precedes both writes, including when the places coincide. -/
def _root_.Kernel.ExchangeOrigin.Site.readEvents {σ : StateSetting} (e : ExchangeOrigin.Site σ) :
    List RowEvent :=
  [.access { kind := .read, place := e.p } none, .access { kind := .read, place := e.q } none]

/-- Retain both singleton reads and the first write, including their known
outputs. The second write uses the saved left name across the first edit.
Only the resolution and storage paths are required at the intermediate
arrival. The unit act leaves the resulting history unchanged. -/
theorem exchange_finish {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} (laws : StateLaws (R.setting src))
    (writes : WritesTake R src env start m prior) (ready : Ready m s f) (found : m.strand? s = some strand)
    (e : ExchangeOrigin.Site (R.setting src)) {mid : ArrivalAt (R.setting src)} {input left right out : SValuation → Prop}
    (i : ActsTaken (R.setting src) e.start [e.i] e.atReads e.atReads input left)
    (j : ActsTaken (R.setting src) (e.start.perform e.i) [e.j] e.atReads e.atReads left right)
    (both : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v → ExchangeOrigin.Captured e v)
    (typed : ∀ v, right v → CoversUnder (R.setting src) e.read e.atReads v →
      ValueTyped e.read v (e.name ++ " operand 0"))
    (first : ActsTaken (R.setting src) e.read [e.put] e.atReads mid right out)
    (edit : e.atReads.store.put e.p (some (.owned e.y)) = some mid.store)
    (placed : mid.place = e.atReads.place)
    (wf : e.read.WellFormed = true)
    (formed : e.read.actsFormed [e.put, e.last, .lit e.name .unit e.unitTy] = true)
    (unit : typedHeld (R.setting src) (.owned .unit) e.unitTy = true)
    (readHistory : ValidOn m s f.readAct e.records e.readEvents e.start e.atReads e.read e.atReads)
    (firstHistory : ValidOn m s f.readAct (e.records ++ e.readEvents) (changeRecords e.p (some (.owned e.y)))
      e.read e.atReads (e.read.perform e.put) mid)
    (row : InRow R src m prior s f
      (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y))) [e.last] (e.read.perform e.put) mid out)
    (known : e.last.WritesTyped (e.read.perform e.put))
    (target : let st := e.read.perform e.put;
      ((st.tyOf (st.canon e.ref)).bind (R.setting src).referent).bind
        (pathTy (R.setting src) · e.right.path) = some e.ty)
    (resolved : ∀ v, out v → CoversUnder (R.setting src) (e.read.perform e.put) mid v →
      ExchangeOrigin.Resolved e (e.read.perform e.put) mid v)
    {t store : Store}
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (e.records ++ e.readEvents ++ changeRecords e.p (some (.owned e.y))) e.q (some (.owned e.x)) t)
    (kept : KeepsReferences ((e.read.perform e.put).perform e.last) f.readAct t store)
    (put : mid.store.put e.q (some (.owned e.x)) = some store) :
    let acts := [e.i, e.j, e.put, e.last, Act.lit e.name .unit e.unitTy]
    let events := e.readEvents ++ (changeRecords e.p (some (.owned e.y)) ++ changeRecords e.q (some (.owned e.x)))
    ∃ b final, ActsTaken.Edge (R.setting src) e.start acts e.atReads b input final ∧
      b.store = store ∧ b.place = e.atReads.place ∧
      ValidOn m s f.readAct e.records events e.start e.atReads (e.start.applyAll acts) b ∧
      ∀ z, final z → contentIn (evalAll (R.setting src) z (e.start.applyAll acts))
        ((e.start.applyAll acts).canon e.name) = some (.owned .unit) ∧
        TypeHolds (e.start.applyAll acts) e.name (.owned .unit) := by
  let p : ExchangeOrigin.Pending e mid out :=
    ⟨input, left, right, .of_one i, .of_one j, both, .of_one first, edit, placed⟩
  simp only [State.actsFormed, Bool.and_true] at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  have one : e.read.actsFormed [e.put] = true := Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
  have saved := FormsProof.valued_kept laws first wf one
    (rootless_one (writing_rootless _ _ _ _ e.writeLeft))
    (x := e.name ++ " operand 0") (h := .owned e.x)
    (fun v hv cv => ⟨(both v hv cv).left, typed v hv cv⟩)
  obtain ⟨b, after, finish, stored, place, valid, _⟩ :=
    writes.finish s f strand ready found e mid out p _ row known target resolved saved t store made kept put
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
