import Whitefoot.DescribeProof.Returns.ObservationPhysical
import Whitefoot.DescribeProof.ReferentVersions.MeasureInterval
import Whitefoot.DescribeProof.ReferentVersions.MeasureEdits
import Whitefoot.DescribeProof.ReferentVersions.Remaining
import Whitefoot.DescribeProof.ReferentVersions.ReturnFields
import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
import Whitefoot.DescribeProof.ReferentVersions.ReturnedRuns
import Whitefoot.DescribeProof.ReferentVersions.ReturnedPaths
import Whitefoot.DescribeProof.ReferentVersions.ChangedPaths
import Whitefoot.DescribeProof.ReferentVersions.ChangedRanges
import Whitefoot.DescribeProof.ReferentVersions.OrdinaryReturns
import Whitefoot.DescribeProof.ReferentVersions.CallRuns

/-! # A call's writes under the caller's typed cuts (#2263) -/

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions Kernel.DescribeProof Kernel.StateProof Kernel.StateProof.CallWrites

example : CallWritesUnderCuts := callWritesUnderCuts

example : LoopsPassTheirEntry → WrittenReferentsThere → TargetVersionsHeld := targetVersionsHeld

#print axioms callWritesUnderCuts
#print axioms targetVersionsHeld
#print axioms called_physical
#print axioms called_spots
#print axioms called_there
#print axioms RowStart.measures_kept

-- Apply both parts at the same argument arrival. Projected writes do
-- not require validity of the parameter holder after the call.
example : EveryRun fun R src s id fn row _ _ history =>
    ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ q pre post info st a1 args a2 params result v,
    SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result →
    WindowCuts row (st.applyAll pre) info v a1 ∧
    ∀ r d c old ty, (st.applyAll pre).formal? r = some d → a1.capture d = some c →
      (st.applyAll pre).rootVer r = some old → (st.applyAll pre).tyOf old = some ty →
      d.mode.isSome = true → ∀ w x, PathAt (st.applyAll pre) info v a1.store r x →
        ∃ cut, TypedCut (R.setting src) row d ty c w a2.store cut ∧ cut <+: x := by
  intro covered _ _ _ _ _ R wit permits src env start received h free m prior so s id g hg body row
    ms p a inputs within trace name q pre post info st a1 args a2 params result v into state taken hv cover ret
  refine ⟨row.windowCuts h.static hg trace name into state taken v hv cover, ?_⟩
  obtain ⟨_, row', begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique row'
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact edge
  have S := (begins st state).acts h.laws formed (known_along h hg listed name).2 taken ⟨v, hv⟩
  intro r d c old ty formal cap root type mode w x path
  exact S.projected_path h.laws (row.selected h hg listed name) call cover ret formal cap root type mode w path

section OrdinaryReturn

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {r old : String} {d : FormalReads} {ty : σ.Ty} {z : Place} {keys : List Place}
  (laws : StateLaws σ) (formed : info.formedIn st = true)
  (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
  (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
  (root : st.rootVer r = some old) (type : st.tyOf old = some ty)

include laws formed cover ret formal cap root type

-- The actual end store supplies presence alone. Selection of the root
-- must itself justify a whole observation in the caller.
example {last : Store} (listed : (r, z) ∈ callPlaces σ st info v a.store)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (occupied : (ownedAt last z).isSome = true) : ReferentThere σ b.store ty (.ref z keys) :=
  returned_written_root laws formed cover ret formal cap root type listed atEnd occupied

-- A proper subplace write preserves the parent's occupancy when the
-- root is not selected. Its type still needs a whole observation.
example {p : Place} (listed : (r, p) ∈ callPlaces σ st info v a.store)
    (outside : (r, z) ∉ callPlaces σ st info v a.store)
    (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false) :
    ReferentThere σ b.store ty (.ref z keys) :=
  returned_below_root laws formed cover ret formal cap root type listed outside whole

end OrdinaryReturn

#print axioms Kernel.ReferentVersions.returned_written_root
#print axioms Kernel.ReferentVersions.returned_below_root

-- Even when other arguments change, an observed parameter with no
-- selected place keeps its version. No end-store value is supplied.
example {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ} {r old new : String} {d : FormalReads} {ty : σ.Ty}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {h : Held} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (tracked : Tracked body.row alive r d)
    (seen : d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false ≠ [])
    (untouched : ∀ p, (r, p) ∉ callPlaces σ st info v a.store) :
    contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new = contentIn (evalAll σ v st) old :=
  S.unchanged_unselected laws selected formed cover ret before formal cap root type next tracked seen untouched

#print axioms Kernel.ReferentVersions.RowStart.unchanged_unselected

-- Neither a current holder nor a whole observation is given. The
-- caller declares a whole write, which can be left untouched.
example {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ} {r old new : String} {d : FormalReads} {ty : σ.Ty}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {last : Store} {h : Held} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (declared : ({ path := [] } : RowRegion) ∈ d.writes)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReferentThere σ b.store ty h :=
  S.returned_whole_parameter laws selected formed cover ret before formal cap root type next changed
    declared atEnd stored

#print axioms Kernel.ReferentVersions.RowStart.returned_whole_parameter

-- A whole read may accompany partial writes. Only the original
-- places actually selected require end-store occupancy.
example {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {last : Store} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (windows : WindowCuts body.row st info v a)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (kept : MeasuresKeptAtReturn body.row st info v a last)
    (reads : ∀ r d, st.formal? r = some d → Tracked body.row alive r d →
      ({ path := [] } : RowRegion) ∈ d.reads)
    (stored : ∀ r d h, st.formal? r = some d → Tracked body.row alive r d → a.capture d = some h →
      ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReturnWrites body.row alive st info v a b := by
  refine S.return_writes laws selected formed cover ret before windows atEnd kept ?_
  intro r d h old new ty formal tracked cap root type next changed
  refine S.returned_observed_parameter laws selected formed cover ret before formal cap root type next
    changed tracked ?_ atEnd (stored r d h formal tracked cap)
  unfold FormalReads.regions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨{ path := [] }, List.mem_append_left _ (reads r d formal tracked), rfl⟩))

#print axioms Kernel.ReferentVersions.RowStart.returned_observed_parameter

-- A call can write a field below a whole read alongside an indexed
-- range or a read-only parameter. Keep the same end store for all three.
example {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {last : Store} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (windows : WindowCuts body.row st info v a)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (kept : MeasuresKeptAtReturn body.row st info v a last)
    (facts : ∀ r d h, st.formal? r = some d → Tracked body.row alive r d → a.capture d = some h →
      (d.reads ≠ [] ∧ d.writes = []) ∨ OccupiedCapture st info v a last r d h ∨
      ((∃ z keys, h = .ref z keys) ∧ ({ path := [] } : RowRegion) ∈ d.reads ∧
        ({ path := [] } : RowRegion) ∉ d.writes)) :
    ReturnWrites body.row alive st info v a b := by
  have stores := S.stores_with_measures laws selected formed cover ret before atEnd kept facts
  exact S.return_writes laws selected formed cover ret before windows atEnd stores.measures stores.present

-- With strict ordinary writes, no selected root or slot needs an
-- occupancy witness. Exclude measure entries in this application.
example {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {last : Store} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (windows : WindowCuts body.row st info v a)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (fields : ∀ e ∈ body.row, e.cat = .writes → ∀ i, RowStep.measure i ∉ e.path.steps)
    (ordinary : ∀ r d h, st.formal? r = some d → Tracked body.row alive r d → a.capture d = some h →
      (∃ z keys, h = .ref z keys) ∧ ({ path := [] } : RowRegion) ∈ d.reads ∧
      ({ path := [] } : RowRegion) ∉ d.writes) :
    ReturnWrites body.row alive st info v a b := by
  have kept : MeasuresKeptAtReturn body.row st info v a last :=
    MeasuresKeptAtReturn.of_enclosing fun e mem cat i step => (fields e mem cat i step).elim
  refine S.return_writes laws selected formed cover ret before windows atEnd kept ?_
  intro r d h old new ty formal tracked cap root type next changed
  obtain ⟨⟨z, keys, rfl⟩, read, strict⟩ := ordinary r d h formal tracked cap
  exact S.returned_partial_parameter laws selected formed cover ret before formal cap root type next
    changed tracked read strict

#print axioms Kernel.ReferentVersions.written_root_declared
#print axioms Kernel.ReferentVersions.RowStart.returned_partial_parameter

-- A present capture and an empty selection cannot change the version.
-- The absence branch of Became requires its own presence argument.
example {Q : Path → Prop} {input new old : Option Held} {p : Owned}
    (fold : Became Q Q input new old) (actual : ownedOf input = some p)
    (empty : ∀ q, ¬ Q q) : new = old := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨_, q, _, diff⟩ := differing_path_of_change fold actual changed
  exact empty q diff.1

-- A whole observation types a surviving slot at its original index.
-- Its presence is independent of the observation's type check.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {r old : String} {d : FormalReads} {ty el : σ.Ty} {base : RunBase} {es keys : List Place}
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true) (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (elem : σ.element ty = some el) (occupied : ∀ z ∈ es, (ownedAt b.store z).isSome = true) :
    ElementsHeld σ b.store ty es := by
  refine ⟨el, elem, ?_⟩
  intro z hz
  obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp (occupied z hz)
  exact ⟨w, found, returned_observed_slot ret formal cap root type mode whole elem hz found⟩

-- Descendant writes need no separate occupancy witness when the
-- observation covers the range and no write covers an entire slot.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {r old : String} {d : FormalReads} {ty el : σ.Ty} {base : RunBase} {es keys : List Place}
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true) (whole : [] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (elem : σ.element ty = some el) {z p : Place} (hz : z ∈ es)
    (listed : (r, p) ∈ callPlaces σ st info v a.store) (hit : p.overlaps z = true)
    (below : ∀ q, (r, q) ∈ callPlaces σ st info v a.store → q.covers z = false) :
    ∃ w, ownedAt b.store z = some w ∧ typedHeld σ (.owned w) el = true :=
  returned_observed_edit ret formal cap root type mode whole elem hz listed hit
    (fun q mem covers => by rw [below q mem] at covers; cases covers)

-- Ask for occupancy only at original slots explicitly selected by
-- the call, and in the actual end store, before supplying a valuation.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {r old : String} {d : FormalReads} {ty : σ.Ty} {base : RunBase} {es keys : List Place}
    {last : Store} (laws : StateLaws σ) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ es, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ∀ z ∈ es, ∀ q, (r, q) ∈ callPlaces σ st info v a.store → q.covers z = true →
      (ownedAt b.store z).isSome = true :=
  returned_slot_from_end laws formed cover ret formal cap root type atEnd stored

#print axioms Kernel.ReferentVersions.covering_slot_eq
#print axioms Kernel.ReferentVersions.returned_slot_from_end
#print axioms Kernel.ReferentVersions.RowStart.returned_observed_range
-- A single frozen index suffices for the element at that ordinal.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {r old : String} {d : FormalReads} {ty el : σ.Ty} {base : RunBase} {es keys : List Place}
    {i : Nat} {z : Place} {w : Owned}
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true)
    (seen : [.index (Int.ofNat i)] ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false)
    (elem : σ.element ty = some el) (slot : es[i]? = some z) (found : ownedAt b.store z = some w) :
    typedHeld σ (.owned w) el = true :=
  returned_indexed_slot ret formal cap root type mode seen elem slot found

-- The caller names individual indices. No whole observation or
-- per-slot observation membership is provided by the application.
example {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {info : CallInfo σ} {r old new : String} {d : FormalReads} {ty : σ.Ty}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {last : Store} {base : RunBase} {es keys : List Place} {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (formal : st.formal? r = some d) (cap : a.capture d = some (.range base es keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (next : (callWritten σ st info).rootVer r = some new)
    (changed : contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old)
    (indexed : ∀ row ∈ d.writes, ∃ x, row = { path := [.index x] })
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (stored : ∀ z ∈ es, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true) :
    ReferentThere σ b.store ty (.range base es keys) :=
  S.returned_indexed_range laws selected formed cover ret before formal cap root type next changed
    indexed atEnd stored

#print axioms Kernel.ReferentVersions.RowStart.returned_indexed_range
#print axioms Kernel.ReferentVersions.returned_indexed_slot
#print axioms Kernel.ReferentVersions.returned_observed_slot
#print axioms Kernel.ReferentVersions.RowStart.changed_range
#print axioms Kernel.ReferentVersions.RowStart.returned_range
#print axioms Kernel.ReferentVersions.ReturnWrites.of_empty
#print axioms Kernel.ReferentVersions.MeasuresKeptAtReturn.of_enclosing
-- Supply only the declaration shapes and occupancy at selected
-- places in the actual end store. All valuations and original paths
-- remain quantified by the run application.
example : EveryRun fun R src s id fn row known used history =>
    ReturnsWith (fun σ entries alive st info v a _ last =>
      ∀ r d h, st.formal? r = some d → Tracked entries alive r d → a.capture d = some h →
        (({ path := [] } : RowRegion) ∈ d.writes ∨
          (∃ base es keys, h = .range base es keys ∧
            ∀ region ∈ d.writes, ∃ x, region = { path := [.index x] })) ∧
        ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true)
      R src s id fn row known used history →
    CallsUnderCuts R src s id fn row known used history :=
  calls_of_occupied

-- Read-only parameters in the same call supply neither a whole
-- declaration nor any occupancy witness.
example : EveryRun fun R src s id fn row known used history =>
    ReturnsWith (fun σ entries alive st info v a _ last =>
      ∀ r d h, st.formal? r = some d → Tracked entries alive r d → a.capture d = some h →
        (d.reads ≠ [] ∧ d.writes = []) ∨
        (({ path := [] } : RowRegion) ∈ d.writes ∨
          (∃ base es keys, h = .range base es keys ∧
            ∀ region ∈ d.writes, ∃ x, region = { path := [.index x] })) ∧
        ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true)
      R src s id fn row known used history →
    CallsUnderCuts R src s id fn row known used history :=
  calls_with_reads

#print axioms Kernel.ReferentVersions.calls_with_reads
#print axioms Kernel.ReferentVersions.RowStart.stores_with_reads
#print axioms Kernel.ReferentVersions.RowStart.stores_of_occupied
#print axioms Kernel.ReferentVersions.calls_of_occupied
#print axioms Kernel.ReferentVersions.calls_of_stores
#print axioms Kernel.ReferentVersions.RowStart.return_writes
#print axioms Kernel.ReferentVersions.return_shapes
#print axioms Kernel.ReferentVersions.returned_field_cut
#print axioms Kernel.ReferentVersions.RowStart.field_or_measure
#print axioms Kernel.ReferentVersions.RowStart.written_path
#print axioms Kernel.ReferentVersions.RowStart.projected_path
#print axioms Kernel.ReferentVersions.RowStart.returned_path

#print axioms Kernel.ReferentVersions.mixed_differences
#print axioms Kernel.ReferentVersions.takes_returned_path

-- A descendant of another written path cannot be a second outermost
-- replacement. The original PathAt and Mixed comparisons still see it.
example {Q : Path → Prop} {w x : Owned} {a b : Path}
    (parent : Q a) (pre : a <+: b) (ne : a ≠ b) : ¬ DifferingWrite Q w x b :=
  fun diff => ne (diff.2.1 a parent pre)

example {Q : Path → Prop} {w x : Owned} {p : Path}
    (left : w.at? p = none) (right : x.at? p = none) : ¬ DifferingWrite Q w x p :=
  fun diff => diff.2.2 (left.trans right.symm)

example {Q : Path → Prop} {w x value : Owned} {p : Path}
    (written : Q p) (first : ∀ z, Q z → z <+: p → z = p)
    (left : w.at? p = none) (right : x.at? p = some value) : DifferingWrite Q w x p :=
  ⟨written, first, by rw [left, right]; simp⟩

example {w x : Owned} {p q : Path} (pre : p <+: q) (same : w.at? p = x.at? p) :
    w.at? q = x.at? q := by
  obtain ⟨tail, rfl⟩ := pre
  rw [rel_at?_append, rel_at?_append, same]

end ReturnedWriteCuts

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions

-- The interval may update sibling fields and slots. Its destinations
-- must have an ordinary address type before each update.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a : ArrivalAt σ} {last : Store} {T : Type}
    {body : Body T} {act : ActId} {known : List (String × FormalReads)}
    (S : RowStart known body act st a) (tc : TypeCells T) (rt : Root → Option T)
    (windows : ∀ r d z keys, st.formal? r = some d → a.capture d = some (.ref z keys) →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter →
      (∃ i, RowStep.measure i ∈ e.path.steps) →
      (∀ f ∈ body.row, f.cat = .writes → f.path.param = d.parameter →
        f.path.below <+: e.path.below → f.path.below = e.path.below) →
      ∃ c : Place, ∃ j b u, z.below e.path.below = c.below [j] ∧ j ≠ Layout.slots ∧
        RowEdit.addressTy tc a.store rt c = some b ∧ tc.elem b = some u)
    (edits : a.store = last ∨ Relation.TransGen (fun s t : Store =>
      ∃ p value ty, s.put p value = some t ∧ RowEdit.addressTy tc s rt p = some ty ∧
        ∃ q ∈ writeEntryPlaces a.entry body act, q.covers p = true) a.store last) :
    MeasuresKeptAtReturn body.row st info v a last :=
  S.measures_of_typed_edits tc rt windows edits

#print axioms Kernel.ReferentVersions.RowStart.measures_of_typed_edits

-- Include the length word itself in a chain that permits layout edits.
example {T : Type} [DecidableEq T] {tc : TypeCells T} {rt : Root → Option T}
    {k : StoreEdits.Limits} {s t : Store} {c : Place} {b u : T}
    (chain : StoreEdits.Chain k tc rt s t) (kept : k.kept (c.below [Layout.len]))
    (addr : RowEdit.addressTy tc s rt c = some b) (elem : tc.elem b = some u) :
    RowEdit.addressTy tc t rt c = some b ∧
      ownedAt t (c.below [Layout.len]) = ownedAt s (c.below [Layout.len]) :=
  support_chain chain kept addr elem (by decide)

#print axioms Kernel.ReferentVersions.support_machine_end

end ReturnedWriteCuts

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions Kernel.DescribeProof

private def nonWriting {σ : StateSetting} (acts : List (Act σ)) : Prop :=
  ∀ op ∈ acts, match op with | .write .. | .through .. => False | _ => True

private theorem nonWriting_no_through {σ : StateSetting} {acts : List (Act σ)}
    (quiet : nonWriting acts) : ∀ ref path wk ver, Act.through ref path wk ver ∉ acts := by
  intro ref path wk ver mem
  exact quiet _ mem

-- No artificial edit list. Use the actual CallEnds witness, including
-- its own arguments, for the selected comparison at the machine endpoint.
example {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {m now made atEnd : Machine SourcePt} {prior past earlier : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy}
    {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {params : List (RootEntry (R.setting src).toRelSetting)}
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {v : SValuation}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    (history : (now :: past) <:+ (m :: prior))
    (call : CallRow R src past s act made earlier f strand store events ctl)
    (ends : CallEnds R src (now :: past) s made earlier f store events params atEnd ctl)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) pre info post)
    (formed : info.argumentsFormed (st.applyAll pre) = true)
    (passed : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (S : RowStart (knownOf R src g) body act (st.applyAll pre) a)
    (entry : a.entry = (R.reading src made earlier s f).entry)
    (windows : ∀ r d z keys, (st.applyAll pre).formal? r = some d → a.capture d = some (.ref z keys) →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter →
      (∃ i, RowStep.measure i ∈ e.path.steps) →
      (∀ other ∈ body.row, other.cat = .writes → other.path.param = d.parameter →
        other.path.below <+: e.path.below → other.path.below = e.path.below) →
      ∃ c : Place, ∃ j t, z.below e.path.below = c.below [j] ∧ j ≠ Layout.slots ∧
        (d.parameter, t, .ref) ∈ body.params ∧ (∀ x, z.root ≠ .constant x) ∧
        (∀ rt, RowEdit.addressTy (R.cells src) a.entry rt z = some t →
          FitsBelow (R.cells src) a.entry rt z →
          ∃ b u, RowEdit.addressTy (R.cells src) a.entry rt c = some b ∧ (R.cells src).elem b = some u) ∧
        ownedAt a.store (c.below [j]) = ownedAt made.store (c.below [j])) :
    MeasuresKeptAtReturn body.row (st.applyAll pre) info v a atEnd.store :=
  S.measures_at_call h covered free so row hg name history call ends into formed passed entry windows

-- Recover the entry and the comparison at each measured word from
-- the argument prefix, keeping the same machine for CallRow and CallEnds.
example {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {m now made atEnd : Machine SourcePt} {prior past earlier : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy}
    {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {params : List (RootEntry (R.setting src).toRelSetting)}
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {v : SValuation}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    (history : (now :: past) <:+ (m :: prior))
    (call : CallRow R src past s act made earlier f strand store events ctl)
    (ends : CallEnds R src (now :: past) s made earlier f store events params atEnd ctl)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) pre info post)
    (formed : info.argumentsFormed (st.applyAll pre) = true)
    (passed : ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    {inputs args : SValuation → Prop}
    (state : R.stateAt src (SPt.of f.point) = some st)
    (initial : RowStart (knownOf R src g) body act st (R.reading src made earlier s f))
    (taken : ActsTaken (R.setting src) st pre (R.reading src made earlier s f) a inputs args)
    (noWrite : nonWriting pre)
    (inputValue : args v) (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (windows : ∀ r d z keys, (st.applyAll pre).formal? r = some d → a.capture d = some (.ref z keys) →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter →
      (∃ i, RowStep.measure i ∈ e.path.steps) →
      (∀ other ∈ body.row, other.cat = .writes → other.path.param = d.parameter →
        other.path.below <+: e.path.below → other.path.below = e.path.below) →
      ∃ c : Place, ∃ j t, z.below e.path.below = c.below [j] ∧ j ≠ Layout.slots ∧
        (d.parameter, t, .ref) ∈ body.params ∧ (∀ x, z.root ≠ .constant x) ∧
        (∀ rt, RowEdit.addressTy (R.cells src) a.entry rt z = some t →
          FitsBelow (R.cells src) a.entry rt z →
          ∃ b u, RowEdit.addressTy (R.cells src) a.entry rt c = some b ∧ (R.cells src).elem b = some u)) :
    MeasuresKeptAtReturn body.row (st.applyAll pre) info v a atEnd.store :=
  measures_after_arguments h covered free so row hg name history call ends into formed passed
    state initial taken (nonWriting_no_through noWrite) inputValue cover windows

#print axioms Kernel.ReferentVersions.measures_after_arguments
#print axioms Kernel.ReferentVersions.RowStart.measures_at_call

end ReturnedWriteCuts

namespace ReturnedWriteCuts

open Kernel Kernel.ReferentVersions Kernel.DescribeProof

example {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts : List (Act (R.setting src))} {prior out : SValuation → Prop} {v : SValuation}
    (h : DescribePremises w permits src env start received)
    (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (noWrite : nonWriting acts)
    (inputValue : out v) (cover : CoversUnder (R.setting src) (st.applyAll acts) b v)
    {r : String} {d : FormalReads} {z : Place} {keys : List Place}
    (formal : (st.applyAll acts).formal? r = some d) (cap : b.capture d = some (.ref z keys))
    (path : Path) : ownedAt b.store (z.below path) = ownedAt a.store (z.below path) :=
  S.argument_contents h hg name listed taken (nonWriting_no_through noWrite) inputValue cover formal cap path

-- Direct stores, including moves of arguments, remain allowed.
example {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {acts : List (Act (R.setting src))} {prior out : SValuation → Prop} {v : SValuation}
    (h : DescribePremises w permits src env start received)
    (S : RowStart (knownOf R src g) body id st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b prior out)
    (noThrough : ∀ ref path wk ver, Act.through ref path wk ver ∉ acts)
    (inputValue : out v) (cover : CoversUnder (R.setting src) (st.applyAll acts) b v)
    {r : String} {d : FormalReads} {z : Place} {keys : List Place}
    (formal : (st.applyAll acts).formal? r = some d) (cap : b.capture d = some (.ref z keys))
    (path : Path) : ownedAt b.store (z.below path) = ownedAt a.store (z.below path) :=
  S.argument_contents h hg name listed taken noThrough inputValue cover formal cap path

#print axioms Kernel.ReferentVersions.RowStart.argument_contents

end ReturnedWriteCuts
