module

public import Whitefoot.DescribeProof.ReferentVersions.OrdinaryReturns
public import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # From the store at the end of a call to cuts on a traced run (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites DescribeProof DescribeProof.FormalsApart

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}

/-- An empty list of substituted writes leaves even the supplied valuation's
old nodes unchanged. This does not require the call to have no arguments. -/
theorem ReturnWrites.of_empty (empty : callWrites σ info st.canon = [])
    (windows : WindowCuts row st info v a) : ReturnWrites row alive st info v a b where
  window := windows
  changed := by
    intro r d h old new ty _ _ _ root _ next changed
    have same : callWritten σ st info = st := by
      rw [callWritten_eq, empty]
      rfl
    rw [same, root] at next
    cases next
    rw [same, evalAll_supply v st _ newInputs_fresh] at changed
    exact False.elim (changed rfl)

/-- If each measure write has an enclosing declaration on the same
parameter, the ordinary typed prefix handles every difference there.
This also applies to rows without measure writes. -/
theorem MeasuresKeptAtReturn.of_enclosing {last : Store}
    (enclosing : ∀ e ∈ row, e.cat = .writes → ∀ i, RowStep.measure i ∈ e.path.steps →
      ∃ other ∈ row, other.cat = .writes ∧ other.path.param = e.path.param ∧
        other.path.below <+: e.path.below ∧ other.path.below ≠ e.path.below) :
    MeasuresKeptAtReturn row st info v a last := by
  intro r d z keys _ _ e mem write param measured _ isolated
  obtain ⟨i, step⟩ := measured
  obtain ⟨other, listed, cat, same, pre, strict⟩ := enclosing e mem write i step
  exact False.elim (strict (isolated other listed cat (same.trans param) pre))

/-- The two store properties still needed for a nonempty call. The second
concerns the supplied arrival, since unselected parts need not have the
same contents as the machine that ended the call. -/
structure ReturnStoreFacts (row : List RowEntry) (alive : String → Prop) (st : State σ)
    (info : CallInfo σ) (v : SValuation) (a b : ArrivalAt σ) (last : Store) : Prop where
  measures : MeasuresKeptAtReturn row st info v a last
  present : ∀ r d h old new ty, st.formal? r = some d → Tracked row alive r d → a.capture d = some h →
    st.rootVer r = some old → st.tyOf old = some ty → (callWritten σ st info).rootVer r = some new →
    contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
      (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old → ReferentThere σ b.store ty h

/-- Expose the actual execution interval of CallEnded, including its own
parameter list. The symbolic return can quantify over another list. -/
def ReturnsWith (facts : ∀ σ : StateSetting, List RowEntry → (String → Prop) → State σ →
    CallInfo σ → SValuation → ArrivalAt σ → ArrivalAt σ → Store → Prop) : RunFact :=
  fun R src s id fn row known used history =>
  ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ q a1 (args : SValuation → Prop) a2 now past made earlier frame strand store events c atEnd passed,
    (now :: past) <:+ ms → CallRow R src past s id made earlier frame strand store events c →
    SPt.of frame.point = p → a = R.reading src made earlier s frame →
    CallEnds R src (now :: past) s made earlier frame store events passed atEnd c →
    (∀ pre info post st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
      R.stateAt src p = some st → ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
        ReturnArgs (R.setting src) (st.applyAll pre) info v passed) →
    R.CallLeaves src (c.goesOnFrom made atEnd) atEnd p q a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    ∀ alive, Lasting known used alive a2 → ValuesUnder row alive (st.applyAll pre) a1 args →
    ∀ params result v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
    CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result →
    ReturnArgs (R.setting src) (st.applyAll pre) info v params →
    callWrites (R.setting src) info (st.applyAll pre).canon ≠ [] →
    facts (R.setting src) row alive (st.applyAll pre) info v a1 a2 atEnd.store

def PhysicalReturns : RunFact := ReturnsWith (fun σ => ReturnStoreFacts (σ := σ))

theorem calls_of_stores : EveryRun fun R src s id fn row known used history =>
    PhysicalReturns R src s id fn row known used history →
    CallsUnderCuts R src s id fn row known used history := by
  intro covered _ _ _ _ _ R w permits src env start received h free m prior so s id g hg body fn stores
    ms p a inputs within trace name q a1 args a2 ended pre post info st into state taken alive lasts before
    params result each v hv cover
  obtain ⟨ret, entry⟩ := each v hv cover
  have windows := fn.windowCuts h.static hg trace name into state taken v hv cover
  by_cases empty : callWrites (R.setting src) info (st.applyAll pre).canon = []
  · exact ReturnWrites.of_empty empty windows
  obtain ⟨now, past, made, earlier, frame, strand, store, events, c, atEnd, passed,
    suffix, ran, point, reading, ends, given, leaves, _⟩ := ended
  have facts := stores ms p a inputs within trace name q a1 args a2 now past made earlier frame strand
    store events c atEnd passed suffix ran point reading ends given leaves pre post info st into state taken
    alive lasts before params result v hv cover ret entry empty
  obtain ⟨_, other, begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := fn.unique other
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact edge
  have S := (begins st state).acts h.laws formed (known_along h hg listed name).2 taken ⟨v, hv⟩
  exact S.return_writes h.laws (fn.selected h hg listed name) call cover ret (before v hv cover)
    windows (leaves.2 pre info post st into state v hv cover) facts.measures facts.present

def OccupiedCapture (st : State σ) (info : CallInfo σ) (v : SValuation) (a : ArrivalAt σ)
    (last : Store) (r : String) (d : FormalReads) (h : Held) : Prop :=
    (({ path := [] } : RowRegion) ∈ d.writes ∨
      (∃ base es keys, h = .range base es keys ∧
        ∀ region ∈ d.writes, ∃ x, region = { path := [.index x] })) ∧
    ∀ z ∈ heldPlaces h, (r, z) ∈ callPlaces σ st info v a.store → (ownedAt last z).isSome = true

/-- For this class of calls the actual end store need only supply
occupied original places explicitly selected for writing. The caller
may name the entire parameter or individual indices of a range. -/
def OccupiedSelections (σ : StateSetting) (entries : List RowEntry) (alive : String → Prop)
    (st : State σ) (info : CallInfo σ) (v : SValuation) (a _b : ArrivalAt σ) (last : Store) : Prop :=
  ∀ r d h, st.formal? r = some d → Tracked entries alive r d → a.capture d = some h →
    OccupiedCapture st info v a last r d h

def SelectionsWithReads (σ : StateSetting) (entries : List RowEntry) (alive : String → Prop)
    (st : State σ) (info : CallInfo σ) (v : SValuation) (a _b : ArrivalAt σ) (last : Store) : Prop :=
  ∀ r d h, st.formal? r = some d → Tracked entries alive r d → a.capture d = some h →
    (d.reads ≠ [] ∧ d.writes = []) ∨ OccupiedCapture st info v a last r d h

private theorem no_selected_write {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {r old : String} {d : FormalReads} {h : Held} {ty : σ.Ty}
    (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (empty : d.writes = []) : ∀ p, (r, p) ∉ callPlaces σ st info v a.store := by
  intro p listed
  obtain ⟨_, mem, _⟩ := attributed_selection formal cap root type (returned_attribution ret listed)
  rw [empty] at mem
  cases mem

/-- With the measure comparison supplied by the interval, a strict
ordinary write below a whole read needs no occupancy witness. -/
theorem RowStart.stores_with_measures {α : Type} {body : Body α} {act : ActId}
    {known : List (String × FormalReads)} {last : Store}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (kept : MeasuresKeptAtReturn body.row st info v a last)
    (facts : ∀ r d h, st.formal? r = some d → Tracked body.row alive r d → a.capture d = some h →
      (d.reads ≠ [] ∧ d.writes = []) ∨ OccupiedCapture st info v a last r d h ∨
      ((∃ z keys, h = .ref z keys) ∧ ({ path := [] } : RowRegion) ∈ d.reads ∧
        ({ path := [] } : RowRegion) ∉ d.writes)) :
    ReturnStoreFacts body.row alive st info v a b last where
  measures := kept
  present := by
    intro r d h old new ty formal tracked cap root type next changed
    rcases facts r d h formal tracked cap with ⟨reads, empty⟩ | ⟨shape, stored⟩ | partialWrite
    · have seen : d.regions σ (frozenIndex st a.entry (evalAll σ v st) d) false ≠ [] := by
        obtain ⟨region, mem⟩ := List.exists_mem_of_ne_nil _ reads
        let eval := frozenIndex st a.entry (evalAll σ v st) d
        have member : region.region eval ∈ d.regions σ eval false := by
          unfold FormalReads.regions
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨region, List.mem_append_left _ mem, rfl⟩))
        intro noneSeen
        change d.regions σ eval false = [] at noneSeen
        rw [noneSeen] at member
        cases member
      exact (changed (S.unchanged_unselected laws selected formed cover ret before formal cap root type next
        tracked seen (no_selected_write ret formal cap root type empty))).elim
    · rcases shape with declared | ⟨base, es, keys, rfl, indexed⟩
      · exact S.returned_whole_parameter laws selected formed cover ret before formal cap root type
          next changed declared atEnd stored
      · exact S.returned_indexed_range laws selected formed cover ret before formal cap root type
          next changed indexed atEnd stored
    obtain ⟨⟨z, keys, rfl⟩, read, strict⟩ := partialWrite
    exact S.returned_partial_parameter laws selected formed cover ret before formal cap root type next
      changed tracked read strict

theorem RowStart.stores_with_reads {α : Type} {body : Body α} {act : ActId}
    {known : List (String × FormalReads)} {last : Store}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (facts : SelectionsWithReads σ body.row alive st info v a b last) :
    ReturnStoreFacts body.row alive st info v a b last := by
  have kept : MeasuresKeptAtReturn body.row st info v a last := by
    intro r d z keys formal cap e mem write param measured _ isolated
    have tracked : Tracked body.row alive r d := tracked_row mem write param fun range => by
      obtain ⟨_, _, _, root, _⟩ := before r d formal
      rw [← captured_mode laws cover formal root (parameter_root (call_rooted formed) formal root) cap] at range
      cases range
    rcases facts r d _ formal tracked cap with ⟨_, empty⟩ | occupied
    · obtain ⟨old, ty, _, root, type, _, _⟩ := before.current laws cover formal
      intro p listed
      exact (no_selected_write ret formal cap root type empty p listed).elim
    rcases occupied.1 with declared | ⟨_, _, _, eq, _⟩
    · obtain ⟨old, ty, _, root, type, _, _⟩ := before.current laws cover formal
      have reached := (S.rows laws selected cover (call_rooted formed)).2
      obtain ⟨other, listed, cat, name, cut⟩ := reached r d old ty _ formal root type cap _ declared
      have bare := CutAt.whole_steps (σ := σ) (ty := ty) (steps := other.path.steps) cut
      have nil : other.path.below = [] := by simp [RowPath.below, bare]
      have same := isolated other listed cat name (by rw [nil]; exact List.nil_prefix)
      obtain ⟨i, step⟩ := measured
      have member : (RowStep.measure i).part ∈ e.path.below := List.mem_map_of_mem (f := RowStep.part) step
      rw [← same, nil] at member
      cases member
    · cases eq
  refine S.stores_with_measures laws selected formed cover ret before atEnd kept ?_
  intro r d h formal tracked cap
  exact (facts r d h formal tracked cap).imp_right Or.inl

theorem RowStart.stores_of_occupied {α : Type} {body : Body α} {act : ActId}
    {known : List (String × FormalReads)} {last : Store}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (atEnd : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (facts : OccupiedSelections σ body.row alive st info v a b last) :
    ReturnStoreFacts body.row alive st info v a b last := by
  exact S.stores_with_reads laws selected formed cover ret before atEnd
    (fun r d h formal tracked cap => Or.inr (facts r d h formal tracked cap))

/-- Specialize the store reduction at the very same call interval,
including the actual parameter list and the supplied valuation. -/
theorem calls_with_reads : EveryRun fun R src s id fn row known used history =>
    ReturnsWith SelectionsWithReads R src s id fn row known used history →
    CallsUnderCuts R src s id fn row known used history := by
  intro covered code roots ways refs typed R w permits src env start received h free m prior so s id g hg body fn facts
  refine calls_of_stores covered code roots ways refs typed R w permits src env start received h free m prior
    so s id g hg body fn ?_
  intro ms p a inputs within trace name q a1 args a2 now past made earlier frame strand
    store events c atEnd passed suffix ran point reading ends given leaves pre post info st into state taken
    alive lasts before params result v hv cover ret entry nonempty
  have occupied := facts ms p a inputs within trace name q a1 args a2 now past made earlier frame strand
    store events c atEnd passed suffix ran point reading ends given leaves pre post info st into state taken
    alive lasts before params result v hv cover ret entry nonempty
  obtain ⟨_, other, begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := fn.unique other
  obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact edge
  have S := (begins st state).acts h.laws formed (known_along h hg listed name).2 taken ⟨v, hv⟩
  exact S.stores_with_reads h.laws (fn.selected h hg listed name) call cover ret (before v hv cover)
    (leaves.2 pre info post st into state v hv cover) occupied

theorem calls_of_occupied : EveryRun fun R src s id fn row known used history =>
    ReturnsWith OccupiedSelections R src s id fn row known used history →
    CallsUnderCuts R src s id fn row known used history := by
  intro covered code roots ways refs typed R w permits src env start received h free m prior so s id g hg body fn facts
  refine calls_with_reads covered code roots ways refs typed R w permits src env start received h free m prior
    so s id g hg body fn ?_
  intro ms p a inputs within trace name q a1 args a2 now past made earlier frame strand
    store events c atEnd passed suffix ran point reading ends given leaves pre post info st into state taken
    alive lasts before params result v hv cover ret entry nonempty
  have occupied := facts ms p a inputs within trace name q a1 args a2 now past made earlier frame strand
    store events c atEnd passed suffix ran point reading ends given leaves pre post info st into state taken
    alive lasts before params result v hv cover ret entry nonempty
  intro r d h formal tracked cap
  exact Or.inr (occupied r d h formal tracked cap)

end Kernel.ReferentVersions
