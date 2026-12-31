module

public import Whitefoot.DescribeProof.Expressions.ExchangeRecords
public import Whitefoot.DescribeProof.Expressions.ExchangePaths
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Expressions.PartReads
public import Whitefoot.DescribeProof.OwnWriteTyped

/-!
# Writing the two saved values and returning unit [OP-11]
-/

@[expose] public section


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

private theorem exchange_ordinary (h : DescribePremises w permits src env start received)
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts st a held)
    {root : String} (own : referentBinding root = none) : st.formal? root = none := by
  obtain ⟨st0, _, before, after, _, transfer, rfl, origin, _⟩ := edge
  have all := transfers_formed R src h.accepts h.reads _ st0 _ transfer
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  obtain ⟨well, initial⟩ := origin.formals h.accepts h.reads h.laws
  have known := applyAll_referents h.laws before well all.1.1 initial
  apply known.ordinary
  intro name eq
  rw [eq, referentBinding_referentName] at own
  cases own

open ReferencesSelect

/-- Only the paths from an ordinary root to the held places are needed
from #2161. The first successful read supplies the value at the end of
the suffix, even when the capture has other elements. -/
def OrdinaryExchangePaths (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ ref steps right ver st a held,
    OnEdge R src m prior s f [.through ref steps (.value right) ver] st a held →
    ∀ v, held v → CoversUnder (R.setting src) st a v → referenceValid st a v ref = true →
    TemporaryResolves (R.setting src) st v a ref →
    ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
    ∀ c ty, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some c →
    (st.tyOf (st.canon ref)).bind (R.setting src).referent = some ty → st.formal? t.root = none →
    ∀ x ∈ c.typedPlaces ty, ∃ u ∈ rootPlaces st a t.root, ∃ path, x.1 = u.1.below path ∧
      TypeLeads (R.setting src) (tagsAt a.store u.1) u.2 path x.2

private theorem exchange_suffix {σ : StateSetting} {store : Store} {idx : String → Option Int}
    {ty : σ.Ty} {c : Held} {steps : SPath} {p : Place} {value : Owned}
    (sel : selectedPlace σ store idx ty c steps = some p) (got : ownedAt store p = some value) :
    ∃ x ∈ c.typedPlaces ty, ∃ q el, p = x.1.below q ∧ TypeLeads σ (tagsAt store x.1) x.2 q el := by
  cases c with
  | owned _ => simp [selectedPlace] at sel
  | ref z ks =>
    obtain ⟨w, q, el, at_, eq, walk, _⟩ := selected_ref sel got
    exact ⟨(z, ty), List.mem_singleton.2 rfl, q, el, eq,
      by change TypeLeads σ (tagsAt store z) ty q el; rw [tagsAt_owned at_]; exact leads_of_walk _ _ _ _ _ walk⟩
  | range b es ks =>
    obtain ⟨_, _, _, t, z, w, q, el, _, _, _, element, member, at_, walk, _, eq⟩ := selected_range sel got
    refine ⟨(z, t), List.mem_flatMap.2 ⟨t, by rw [element]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨z, List.mem_of_getElem? member, rfl⟩⟩, q, el, eq, ?_⟩
    change TypeLeads σ (tagsAt store z) t q el
    rw [tagsAt_owned at_]
    exact leads_of_walk _ _ _ _ _ walk

/-- A capture can supply a physical offset without a symbolic path from
the root. Compose the way to the captured element with the remaining
steps, using agreement with the ordinary root's version. -/
private theorem exchange_capture (led : OrdinaryExchangePaths R src m prior s f)
    {ref ver right : String} {steps : SPath} {v z : SValuation} {p : Place} {t : RefTarget}
    (edge : OnEdge R src m prior s f [.through ref steps (.value right) ver] st a held)
    (hv : held v) (before : CoversUnder (R.setting src) st a v)
    (same : evalAll (R.setting src) z st = evalAll (R.setting src) v st)
    (valid : referenceValid st a v ref = true)
    (resolves : TemporaryResolves (R.setting src) st v a ref)
    (only : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t])
    (place : throughPlace (R.setting src) st v a.store ref t steps = some p)
    {T : State (R.setting src)} {old : String} {ty : (R.setting src).Ty} {base : Place} {path : Path} {y : Owned}
    (change : Writes.Wrote st T a z t.root old ty base p path (some (.owned y)))
    (own : st.formal? t.root = none) {x : Owned} (got : ownedAt a.store p = some x) (A : Owned)
    (value : contentIn (evalAll (R.setting src) z st) old = some (.owned A)) :
    ∃ el, TypeLeads (R.setting src) (tagsIn A) ty path el := by
  obtain ⟨c, rty, hc, hrty, sel⟩ := OwnWriteTyped.through_parts place
  have leads := led ref steps right ver st a held edge v hv before valid resolves t only c rty hc hrty own
  obtain ⟨x, hx, q, el, eq, way⟩ := exchange_suffix sel got
  obtain ⟨u, hu, b, at_, first⟩ := leads x hx
  simp only [rootPlaces, change.rootVer, Option.bind_some, change.oldTy, own, change.place,
    Option.map_some, Option.toList_some, List.mem_singleton] at hu
  subst u
  dsimp only at at_ first
  have lands := change.lands
  unfold Writes.Lands at lands
  rw [FormsProof.unprojected own] at lands
  have end_ : base.below path = base.below (b ++ q) := by
    rw [← show p = base.below path from lands, eq, at_]
    simp only [Place.below, List.append_assoc]
  have paths : path = b ++ q := List.append_cancel_left (congrArg Place.path end_)
  obtain ⟨p0, hp, agree⟩ := before.2.2.2.1 (t.root, old) (mem_of_lookup _ change.rootVer)
  dsimp only at hp agree
  cases Option.some.inj (change.place.symm.trans hp)
  unfold RootAgreement at agree
  rw [own] at agree
  have got : ownedAt a.store base = some A := by
    unfold ownedAt
    rw [agree.1, ← same, value]
  rw [paths, ← tagsAt_owned got]
  refine ⟨el, leads_append first ?_⟩
  rw [tagsAt_below, ← at_]
  exact way

/-- The remaining address obligation for a write through a reference.
At the cut between the writes, only the reference determines the
destination. A root also known for reading is unused by PlaceAt.writing. -/
def ExchangeThrough (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (acc : List RowEvent)
    (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (i j : Act (R.setting src)) (result : String) (ty : (R.setting src).Ty)
    (p q : Place) (r : PlaceAt) (y : Owned) (mid : Store) : Prop :=
  ∀ b out, ActsTaken (R.setting src) st [i] a b held out → b.store = mid → b.place = a.place →
      InRow R src m prior s f (acc ++ changeRecords p (some (.owned y))) [j, .lit result .unit ty] (st.perform i) b out →
      ∀ z, out z → CoversUnder (R.setting src) (st.perform i) b z →
      ∀ v, held v → CoversUnder (R.setting src) st a v →
      evalAll (R.setting src) z st = evalAll (R.setting src) v st → z.place = v.place → z.took = v.took →
      ∀ root old ty base path, Writes.Wrote st (st.perform i) a z root old ty base p path (some (.owned y)) →
      r.through ≠ none → ({ r with root := none } : PlaceAt).Is (st.perform i) b z q

/-- The first write takes the right value. Keep the left value by its
name through that write. Only the right address must be checked again
at the intermediate arrival. -/
theorem exchange_store (h : DescribePremises w permits src env start received)
    (writes : WritesTake R src env start m prior) (led : OrdinaryExchangePaths R src m prior s f)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {p q : Place} {l r : PlaceAt} {x y : Owned} {mid last u v : Store} {i j : Act (R.setting src)}
    {left right fst snd result : String} {ty : (R.setting src).Ty}
    (wi : l.writing right fst = some i) (wj : r.writing left snd = some j)
    (row : InRow R src m prior s f acc [i, j, .lit result .unit ty] st a held)
    (ti : i.WritesTyped st) (tj : j.WritesTyped (st.perform i)) (unit : (R.setting src).typed .unit ty = true)
    (sx : Saved st a held left (.owned x)) (sy : Saved st a held right (.owned y))
    (read : a.store.get? p = some (.owned x))
    (one : a.store.put p (some (.owned y)) = some mid) (two : mid.put q (some (.owned x)) = some last)
    (made : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p (some (.owned y)) u)
    (kept : KeepsReferences (st.perform i) f.readAct u mid)
    (made' : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (acc ++ changeRecords p (some (.owned y))) q (some (.owned x)) v)
    (kept' : KeepsReferences ((st.perform i).perform j) f.readAct v last)
    (first : ∀ z, held z → CoversUnder (R.setting src) st a z → l.Is st a z p)
    (other : ∀ z, held z → CoversUnder (R.setting src) st a z → r.Is st a z q)
    (safe : p.covers q = true → p = q)
    (second : ExchangeThrough R src m prior s f acc st a held i j result ty p q r y mid) :
    let acts := [i, j, Act.lit result .unit ty]
    ∃ c out, ActsTaken (R.setting src) st acts a c held out ∧ c.store = last ∧ c.place = a.place ∧
      ValidOn m s f.readAct acc (changeRecords p (some (.owned y)) ++ changeRecords q (some (.owned x))) st a (st.applyAll acts) c ∧
      ∀ z, out z → contentIn (evalAll (R.setting src) z (st.applyAll acts)) ((st.applyAll acts).canon result) =
        some (.owned .unit) ∧ TypeHolds (st.applyAll acts) result (.owned .unit) := by
  obtain ⟨wf, formed⟩ := row.1.formed h.accepts h.reads h.laws
  obtain ⟨b, after, taken, store, places, valid, next⟩ :=
    exchange_write writes ready found row ti (fun z hz covers =>
      FormsProof.writing_written wi (first z hz covers) (sy z hz covers)) made kept one
  have fi : st.actsFormed [i] = true :=
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp formed).1, rfl⟩
  have saved : Saved (st.perform i) b after left (.owned x) :=
    FormsProof.valued_kept h.laws taken wf fi (rootless_one (writing_rootless _ _ _ _ wi)) sx
  have target : ∀ z, after z → CoversUnder (R.setting src) (st.perform i) b z →
      Kernel.WrittenAt (st.perform i) z b q (some (.owned x)) j ∧ WriteStands (st.perform i) z b j := by
    intro z hz covers
    obtain ⟨v, hv, before, memo, same, took, root, address, old, t, base, path, change⟩ :=
      exchange_wrote h.laws wf wi (RootTypes.formed_one fi) taken places (p := p) (y := .owned y) (by rw [store]; exact one)
        (fun u hu cu => (FormsProof.writing_written wi (first u hu cu) (sy u hu cu)).1) hz covers
    by_cases direct : r.through = none
    · refine FormsProof.writing_written wj ?_ (saved z hz covers)
      by_cases whole : r.path = []
      · exact exchange_whole h.laws wf before same change direct whole (other v hv before)
      by_cases here : r.root = some root
      · obtain ⟨found, own⟩ := (other v hv before).1 root here
        have ordinary := exchange_ordinary h row.1 (own direct)
        have plain := FormsProof.unprojected ordinary
        have loc : z.place root = some base := by rw [same, before.2.1, change.place]
        refine ⟨fun name named => ?_, fun ref ref_ => by rw [direct] at ref_; cases ref_⟩
        cases Option.some.inj (here.symm.trans named)
        refine ⟨?_, own⟩
        unfold placeUnder at found ⊢
        rw [change.rooted.canon]
        rw [← Writes.placeAtPath_val same memo] at found
        refine exchange_path_same h.laws change plain loc ?_ safe
          (FormsProof.known_subscripts (FormsProof.placeUnder_indexed (path := r.path) found)).2 found
        rcases address with ⟨steps, atPath⟩ | ⟨ref, target, through, only, rfl, place⟩
        · exact exchange_way change plain loc atPath
        have on : OnEdge R src m prior s f [i] st a held :=
          onEdge_first (xs := [i]) (ys := [j, .lit result .unit ty]) row.1
        obtain ⟨_, validRef, resolves⟩ := (first v hv before).2 ref through
        simp only [PlaceAt.writing, through, Option.some.injEq] at wi
        rw [← wi] at on
        have got : ownedAt a.store p = some x := by unfold ownedAt; rw [read]
        exact exchange_capture led on hv before memo validRef resolves only place change ordinary got
      exact exchange_direct_other wf change memo same direct here (other v hv before)
    · have through : ({ r with root := none } : PlaceAt).writing left snd = some j := by
        cases hr : r.through with
        | none => exact absurd hr direct
        | some ref => simpa only [PlaceAt.writing, hr] using wj
      exact FormsProof.writing_written through
        (second b after taken store places next z hz covers v hv before memo same took root old t base path change direct)
        (saved z hz covers)
  obtain ⟨c, out, written, final, placed, valid', done⟩ :=
    exchange_write writes ready found next tj target
      made' kept' (by rw [store]; exact two)
  let S := (st.perform i).perform j
  obtain ⟨well, lit⟩ := done.1.formed h.accepts h.reads h.laws
  have typed : typedHeld (R.setting src) (.owned .unit) ty = true :=
    Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed h.laws unit, unit⟩
  obtain ⟨returns, value⟩ := named_after (prior := out) fun z _ _ =>
    lit_named h.laws well (RootTypes.formed_one lit) typed c z
  have silent : ValidOn m s f.readAct (acc ++ changeRecords p (some (.owned y)) ++ changeRecords q (some (.owned x)))
      [] S c (S.perform (.lit result .unit ty)) c :=
    validOn_reads (fun _ mem => by cases mem) done.2.1 (addValue_roots S result (.lit .unit) ty) rfl
  have finish := validOn_after valid' silent
  rw [List.append_nil] at finish
  exact ⟨c, _, taken.append (written.append returns), final, placed.trans places, validOn_after valid finish, value⟩

end Kernel.DescribeProof
