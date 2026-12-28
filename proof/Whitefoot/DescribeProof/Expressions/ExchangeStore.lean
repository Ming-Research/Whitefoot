import Whitefoot.DescribeProof.Expressions.ExchangeRecords
import Whitefoot.DescribeProof.Expressions.ExchangePaths
import Whitefoot.DescribeProof.Expressions.OwnNames
import Whitefoot.DescribeProof.Expressions.PartReads

/-!
# Writing the two saved values and returning unit [OP-11]
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Extend
open _root_.Kernel.DescribeProof.Formed (writing_rootless rootless_one)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {prior : List (Machine SourcePt)} {held : SValuation → Prop}

/-- The value named by an earlier read, with the type needed by a write. -/
def Saved {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (held : SValuation → Prop)
    (name : String) (value : Held) : Prop :=
  ∀ v, held v → CoversUnder σ st a v →
    contentIn (evalAll σ v st) (st.canon name) = some value ∧ ValueTyped st v name

private theorem exchange_plain (h : DescribePremises w permits src env start received)
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts st a held)
    {root : String} (own : referentBinding root = none) : st.projectionOf root = none := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, origin, _⟩ := edge
  have all := transfers_formed R src h.accepts h.reads _ st0 _ transfer
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  obtain ⟨well, initial⟩ := origin.formals h.accepts h.reads h.laws
  have known := applyAll_referents h.laws before well all.1.1 initial
  apply FormsProof.unprojected
  apply known.ordinary
  intro name eq
  rw [eq, referentBinding_referentName] at own
  cases own

/-- The first write takes the right value. Keep the left value by its
name through that write. Only the right address must be checked again
at the intermediate arrival. -/
theorem exchange_store (h : DescribePremises w permits src env start received)
    (writes : WritesTake R src env start m prior) (ready : Ready m s f) (found : m.strand? s = some strand)
    {p q : Place} {l r : PlaceAt} {x : Held} {y : Owned} {mid last u v : Store} {i j : Act (R.setting src)}
    {left right fst snd result : String} {ty : (R.setting src).Ty}
    (wi : l.writing right fst = some i) (wj : r.writing left snd = some j)
    (row : InRow R src m prior s f acc [i, j, .lit result .unit ty] st a held)
    (ti : i.WritesTyped st) (tj : j.WritesTyped (st.perform i)) (unit : (R.setting src).typed .unit ty = true)
    (sx : Saved st a held left x) (sy : Saved st a held right (.owned y))
    (one : a.store.put p (some (.owned y)) = some mid) (two : mid.put q (some x) = some last)
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p (some (.owned y)) u)
    (kept : KeepsReferences (st.perform i) f.readAct u mid)
    (made' : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (acc ++ changeRecords p (some (.owned y))) q (some x) v)
    (kept' : KeepsReferences ((st.perform i).perform j) f.readAct v last)
    (first : ∀ z, held z → CoversUnder (R.setting src) st a z → l.Is st a z p)
    (other : ∀ z, held z → CoversUnder (R.setting src) st a z → r.Is st a z q)
    (safe : p.covers q = true → p = q)
    (second : ∀ b out, ActsTaken (R.setting src) st [i] a b held out → b.store = mid → b.place = a.place →
      InRow R src m prior s f (acc ++ changeRecords p (some (.owned y))) [j, .lit result .unit ty] (st.perform i) b out →
      ∀ z, out z → CoversUnder (R.setting src) (st.perform i) b z →
      ∀ root old ty base path, Writes.Wrote st (st.perform i) a z root old ty base p path (some (.owned y)) →
      (r.through ≠ none ∨ r.root = some root ∧
        ∃ ref steps pos, rangeAddress (R.setting src) st z (st.rangeSource root ref) steps = some (p, pos)) → r.Is (st.perform i) b z q) :
    let acts := [i, j, Act.lit result .unit ty]
    ∃ c out, ActsTaken (R.setting src) st acts a c held out ∧ c.store = last ∧ c.place = a.place ∧
      ValidOn m s f.readAct acc (changeRecords p (some (.owned y)) ++ changeRecords q (some x)) st a (st.applyAll acts) c ∧
      ∀ z, out z → contentIn (evalAll (R.setting src) z (st.applyAll acts)) ((st.applyAll acts).canon result) =
        some (.owned .unit) ∧ TypeHolds (st.applyAll acts) result (.owned .unit) := by
  obtain ⟨wf, formed⟩ := row.1.formed h.accepts h.reads h.laws
  obtain ⟨b, after, taken, store, places, valid, next⟩ :=
    exchange_write writes ready found row ti (fun z hz covers =>
      FormsProof.writing_written wi (first z hz covers) (sy z hz covers)) made kept one
  have fi : st.actsFormed [i] = true :=
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp formed).1, rfl⟩
  have saved : Saved (st.perform i) b after left x :=
    FormsProof.valued_kept h.laws taken wf fi (rootless_one (writing_rootless _ _ _ _ wi)) sx
  have target : ∀ z, after z → CoversUnder (R.setting src) (st.perform i) b z → r.Is (st.perform i) b z q := by
    intro z hz covers
    obtain ⟨v, hv, before, memo, same, _, root, address, old, t, base, path, change⟩ :=
      exchange_wrote h.laws wf wi (RootTypes.formed_one fi) taken places (p := p) (y := .owned y) (by rw [store]; exact one)
        (fun u hu cu => (FormsProof.writing_written wi (first u hu cu) (sy u hu cu)).1) hz covers
    have remaining := second b after taken store places next z hz covers root old t base path change
    by_cases direct : r.through = none
    · by_cases whole : r.path = []
      · exact exchange_whole h.laws wf before same change direct whole (other v hv before)
      by_cases here : r.root = some root
      · rcases address with ⟨steps, atPath⟩ | range
        · obtain ⟨found, own⟩ := (other v hv before).1 root here
          have plain := exchange_plain h row.1 (own direct)
          have loc : z.place root = some base := by rw [same, before.2.1, change.place]
          refine ⟨fun name named => ?_, fun ref ref_ => by rw [direct] at ref_; cases ref_⟩
          cases Option.some.inj (here.symm.trans named)
          refine ⟨?_, own⟩
          unfold placeUnder at found ⊢
          rw [change.rooted.canon]
          rw [← Writes.placeAtPath_val same memo] at found
          exact exchange_path_same h.laws change plain loc (exchange_way change plain loc atPath) safe
            (FormsProof.known_subscripts (FormsProof.placeUnder_indexed (path := r.path) found)).2 found
        · exact remaining (.inr ⟨here, range⟩)
      exact exchange_direct_other wf change memo same direct here (other v hv before)
    · exact remaining (.inl direct)
  obtain ⟨c, out, written, final, placed, valid', done⟩ :=
    exchange_write writes ready found next tj (fun z hz covers =>
      FormsProof.writing_written wj (target z hz covers) (saved z hz covers))
      made' kept' (by rw [store]; exact two)
  let S := (st.perform i).perform j
  obtain ⟨well, lit⟩ := done.1.formed h.accepts h.reads h.laws
  have typed : typedHeld (R.setting src) (.owned .unit) ty = true :=
    Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed h.laws unit, unit⟩
  obtain ⟨returns, value⟩ := named_after (prior := out) fun z _ _ =>
    lit_named h.laws well (RootTypes.formed_one lit) typed c z
  have silent : ValidOn m s f.readAct (acc ++ changeRecords p (some (.owned y)) ++ changeRecords q (some x))
      [] S c (S.perform (.lit result .unit ty)) c :=
    validOn_reads (fun _ mem => by cases mem) done.2.1 (addValue_roots S result (.lit .unit) ty) rfl
  have finish := validOn_after valid' silent
  rw [List.append_nil] at finish
  exact ⟨c, _, taken.append (written.append returns), final, placed.trans places, validOn_after valid finish, value⟩

end Kernel.DescribeProof
