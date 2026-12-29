import Fixtures.ArgumentRuns
import Whitefoot.DescribeProof.MeasureCalls
import Whitefoot.DescribeProof.MeasureRanges
import Whitefoot.SecondCaseState
import Whitefoot.StateProof.Header.Backedge
import Whitefoot.DescribeProof.MeasureTransfers

/-!
# The content behind a length observation

Keep the descriptor fixed when changing an element's type. For a window,
check occupancy after each of the two possible first writes and after both.
-/

namespace MeasureContents

open Kernel Kernel.StateProof

private def words := MT.owned (arrayTy (.int 64 false) 2)

private def pair (bits : Nat) :=
  OwnFixture.storage 2 2 0 [some (.int bits false 7), some (u64V 9)]

private def observedLength (w : Owned) :=
  observePath secondCaseStateSetting (fun _ => none) [.measure "len"] [] words (some w) false

#guard secondCaseStateSetting.measure words "len" (pair 64) == some 2
#guard secondCaseStateSetting.measure words "len" (pair 8) == some 2
#guard decide (observedLength (pair 64) = observedLength (pair 8))
#guard secondCaseTyped (pair 64) words
#guard !secondCaseTyped (pair 8) words

open ArgumentRuns (window)

private def shaped (w : Owned) := windowShaped OwnFixture.cells "Slots<u64>" w
private def returned := window 1 2
private def lengthFirst := takeShared returned (window 0 2) [Layout.len]
private def slotFirst := takeShared returned (window 0 2) (Layout.slotPath 0)

#guard shaped (window 0 2)
#guard shaped returned
#guard !shaped lengthFirst
#guard !shaped slotFirst
#guard (Held.owned (takeShared returned lengthFirst (Layout.slotPath 0))).same (.owned returned)
#guard (Held.owned (takeShared returned slotFirst [Layout.len])).same (.owned returned)

-- The new room starts vacant, even when the input supplying its size
-- has a second element. The old first element survives.
private def moreRoom := roomFrom (window 2 3) (window 1 1) [Layout.slots]
#guard (Held.owned (takeFrom (window 2 3) moreRoom [Layout.cap])).same (.owned (window 1 3))

-- The first element of the suffix starts at ordinal one in the parent.
private def parent : Place := ⟨.constant "a", []⟩
private def element (i : Nat) := parent.below (Layout.slotPath i)
private def source : RangeSource := { root := "a", ref := "suffix", projection := some "capture" }
#guard source.versionPath none (some (.range parent.run [element 3, element 4]))
  ((element 4).below [2]) == some [1, 2]

-- Offset zero of the suffix reads the parent's second element. The
-- first element has another type and does not enter the projection.
private def mixed := Owned.agg false 0 (.ofList [some (.int 8 false 7), some (u64V 9)])
private def suffix := source.contents none (some (.range parent.run [element 3, element 4]))
  (some (.range parent.run [element 4])) (some mixed)
#guard (suffix.bind (·.at? [0])).any fun x => secondCaseTyped x (.owned (.int 64 false))
#guard (mixed.at? [0]).any fun x => !secondCaseTyped x (.owned (.int 64 false))
#guard decide (suffix.bind (·.at? [0]) = mixed.at? [1])

example {σ : StateSetting} (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (entry : EntryArrival σ sig a) :
    CoversUnder σ (entryRoots σ sig) a (entryValuation σ sig a) :=
  entryRoots_covered_at laws entry

example {σ : StateSetting} {s : State σ} {v : SValuation} {S : Bool → Store}
    {m : ReadMap} {u : ReadUse} {b : Bool} {y : String} {h : Held} {target : σ.Ty}
    {P : Bool → Owned → Prop} {W : Owned} (sel : u.selection = some b)
    (mapped : u.mapped m = some y) (legs : Mapped s v S m u.root h target P)
    (single : m.length u.root = none) (capture : captureContents (S b) h = some W)
    (physical : (∀ p es ks, h ≠ .range p es ks) → typedHeld σ (.owned W) target = true)
    (version : (∀ p es ks, h ≠ .range p es ks) → ∀ x, P b x → typedHeld σ (.owned x) target = true) :
    ∃ x, Holds1 s v y x target ∧ typedHeld σ (.owned x) target = true :=
  PointValues.mapped_typed_of_version sel mapped legs single capture physical version

-- The caller retains the supplied valuation as it resumes, before
-- extending the facts with the next round of measure reads.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {v : SValuation} {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a a' params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history)) :
    ∃ w, FromCall st info a a' result.held prior w ∧ CoversUnder σ (callContinuation σ st info) a' w ∧
      (∃ u, KeepsInputs (callValued σ st info) u w ∧
        CallWrites.Reached st u (rootContent st a') (CallWrites.PathAt st info u a.store)
          (CallWrites.PathAt st info u a.store) (callWritten σ st info) ∧
        CallWrites.Storing st (callWritten σ st info) info a a' u (callValued σ st info)) ∧
      ∀ c ∈ info.returnClauses, ∀ u ∈ c.1.readUses, ∀ b y, u.selection = some b →
        u.mapped (callReadMap σ st info).2 = some y → (callReadMap σ st info).2.length u.root = none →
        ∃ x ty, Holds1 (callContinuation σ st info) w y x ty ∧ typedHeld σ (.owned x) ty = true := by
  obtain ⟨w, fromCall, raw, ⟨u, _, _, _, kept, _, _, reached, stored⟩, selections⟩ :=
    call_inputs laws wf formed input covered returned args res posts invs
  exact ⟨w, fromCall, raw, ⟨u, kept, reached, stored⟩, selections⟩

end MeasureContents

namespace MeasureContents

open Kernel Kernel.StateProof

variable {σ : StateSetting} {a b : ArrivalAt σ} {st : State σ} {v : SValuation}
  {prior out : SValuation → Prop}

-- The caller chooses the input. A later ordinary root read must use the
-- value reached from that choice, including when a name was reused.
example {acts : List (Act σ)} (laws : StateLaws σ) (taken : ActsTaken σ st acts a b prior out)
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (input : prior v) (cover : CoversUnder σ st a v) :
    ∃ w, out w ∧ KeepsInputs st v w ∧
      ∀ r ver ty path y x, (st.applyAll acts).formal? r = none →
        (st.applyAll acts).rootVer r = some ver → (st.applyAll acts).tyOf ver = some ty →
        Bounds.ReadsAt (st.applyAll acts) ver path y →
        contentIn (evalAll σ w (st.applyAll acts)) y = some (.owned x) →
        ∃ target, Holds1 (st.applyAll acts) w y x target ∧ typedHeld σ (.owned x) target = true := by
  obtain ⟨w, accepted, kept, after, _⟩ := acts_inputs laws taken wf formed input cover
  exact ⟨w, accepted, kept, fun _ _ _ _ _ _ plain root type read value =>
    ordinary_read_at laws after plain root type read value⟩

-- The summary values and clause inputs belong to the same iteration.
example {derives : State σ → Obligation → Bool} {h : HeaderInfo} {nexts : List (State σ)}
    {s : State σ} (sound : DerivesSound σ derives) (arrived : ArrivesAtHeader σ st h nexts s a v)
    (apart : (headerValues σ derives st h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derives h st nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derives st h) a h.stated (FromHeader st s h a prior)) :
    ∃ u w, FromHeader st s h a prior w ∧ CoversUnder σ (header σ derives st h) a w ∧
      CoversUnder σ (headerSummaries st h) a u ∧ KeepsHeaderValues σ st h u w := by
  obtain ⟨u, w, fromHeader, covered, summaries, kept, _⟩ :=
    header_inputs sound arrived apart accepted input available
  exact ⟨u, w, fromHeader, covered, summaries, kept⟩

open HeaderPlaces

-- A partial version at the actual input, before overlaying from the store.
example {h : HeaderInfo} {nexts : List (State σ)} {s : State σ} {r old now : String}
    {ty : σ.Ty} {x y : Owned} (arrived : ArrivesAtHeader σ st h nexts s a v)
    (kept : h.keptByNexts st nexts = true) (part : h.takesPart r = true)
    (first : st.rootVer r = some old) (last : s.rootVer r = some now) (type : st.tyOf old = some ty)
    (start : contentValue (evalAll σ v st) old = some x)
    (finish : contentValue (evalAll σ v s) now = some y) :
    DiffersAt (namedAt σ (h.placesOf r) (st.projectionOf r).isSome ty)
      (roomsAt σ (h.placesOf r) (st.projectionOf r).isSome ty) x y :=
  header_input_differs arrived kept part first last type start finish

end MeasureContents

namespace MeasureContents

open Kernel Kernel.StateProof

-- The integer named by a mapped length is the size of this capture.
example {I : ChapterInput} {st : State I.chapterSetting} {v : SValuation} {m : ReadMap}
    {u : ReadUse} {b : Bool} {y : String} {S : Bool → Store} {target : I.chapterSetting.Ty}
    {P : Bool → Owned → Prop} {base : RunBase} {es ks : List Place} {t : Term}
    (wf : st.WellFormed = true) (sel : u.selection = some b) (mapped : u.mapped m = some y)
    (len : u.term = .measure (.deref t) "len")
    (legs : Mapped st v S m u.root (.range base es ks) target P) :
    Holds1 st v y (.int 64 false (Int.ofNat es.length)) (I.chapterSetting.int 64 false) ∧
      typedHeld I.chapterSetting (.owned (.int 64 false (Int.ofNat es.length)))
        (I.chapterSetting.int 64 false) = true :=
  mapped_length_typed wf sel mapped len legs

-- A suffix uses its own index i and the original version uses j.
example {σ : StateSetting} {ty : σ.Ty} {src : RangeSource} {base : Option Place}
    {b d : RunBase} {es ks ps qs : List Place} {c : String} {w : Option Owned} {z x : Owned}
    {i j : Nat} {q : Place} (laws : StateLaws σ) (projected : src.projection = some c)
    (apart : placesApart es = true) (parentSlot : es[j]? = some q) (slot : ps[i]? = some q)
    (typed : ReadBase σ ty w true)
    (contents : src.contents base (some (.range b es ks)) (some (.range d ps qs)) w = some z)
    (present : z.at? [i] = some x) :
    w.bind (·.at? [j]) = some x ∧ ∃ el, σ.element ty = some el ∧ typedHeld σ (.owned x) el = true :=
  projected_element_typed laws projected apart parentSlot slot typed contents present

end MeasureContents

namespace MeasureContents

open Kernel Kernel.StateProof Kernel.StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

-- The table uses the pre-call versions even if the region fold changed a
-- window. Compare only the targets that yielded a reference operand.
example {op : String} {k : Nat} {t : TableTarget} {old new : Owned}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (returned : CallReturned σ st info v a b params result) (row : σ.rowOp info.callee = some op)
    (windows : ∀ target ∈ (tableCall st info op).targets, ∀ p q,
      target.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) target.before).bind (·.at? q) = ownedAt a.store p)
    (member : (k, t) ∈ (tableCall st info op).windows)
    (put : (tableCall st info op).puts σ v (evalAll σ v st) st.tyOf k t old = some new) :
    ∃ p q, t.place v (evalAll σ v st) = some (p, q) ∧ (windowPlaces params)[k]? = some p ∧
      new.at? q = ownedAt b.store p ∧ ∀ r, ¬ q <+: r → ¬ r <+: q → new.at? r = old.at? r :=
  stored_window_at wf formed args returned row windows member put

-- A failed put or an unselected path retains its prior content.
example {op : String} {k : Nat} {t : TableTarget} {before name : String} {ty : σ.Ty}
    {u : SValuation} (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a b params result) (row : σ.rowOp info.callee = some op)
    (member : (k, t) ∈ (tableCall st info op).windows)
    (supply : u = v.supply (CallWrites.newInputs st (callWritten σ st info) (rootContent st b)))
    (node : (callValued σ st info).node? name =
      some ⟨name, .ver (.stored before (tableCall st info op) k t), ty⟩) :
    let memo := evalAll σ u (callValued σ st info)
    contentIn memo name = match (contentValue memo before).bind
        ((tableCall st info op).puts σ v (evalAll σ v st) st.tyOf k t) with
      | some x => some (.owned x)
      | none => contentIn memo before :=
  stored_content_at laws wf formed returned row member supply node

-- The frame at a cut includes vacant places, and other roots are
-- separated only from this cut.
example {r : String} {h : Held} {cut : Path} {z : Place}
    (returned : CallReturned σ st info v a b params result)
    (capture : Captured st v a b r h) (path : placeOf h cut = some z)
    (apart : ∀ p, OtherAt st info v a.store r p → p.overlaps z = false) :
    ∀ tail, (∀ q, PathAt st info v a.store r q → ¬ q <+: (cut ++ tail) ∧ ¬ (cut ++ tail) <+: q) →
      ownedAt a.store (z.below tail) = ownedAt b.store (z.below tail) :=
  call_cut_frame returned capture path apart

end MeasureContents
