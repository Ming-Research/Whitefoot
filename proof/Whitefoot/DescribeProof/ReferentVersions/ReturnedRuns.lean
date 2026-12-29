import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # From the store at the end of a call to cuts on a traced run (#2263) -/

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
  intro r d z keys _ _ e mem write param measured isolated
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
def PhysicalReturns : RunFact := fun R src s id fn row known used history =>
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
    ReturnStoreFacts row alive (st.applyAll pre) info v a1 a2 atEnd.store

theorem calls_of_stores : EveryRun fun R src s id fn row known used history =>
    PhysicalReturns R src s id fn row known used history →
    CallsUnderCuts R src s id fn row known used history := by
  intro covered _ _ _ _ _ R w permits src env start received h free m prior so s id g hg body fn stores
    ms p a inputs within trace name q a1 args a2 ended pre post info st into state taken alive lasts before
    params result v hv cover ret entry
  have windows := fn.windowCuts h.static hg trace name into state taken v hv cover
  by_cases empty : callWrites (R.setting src) info (st.applyAll pre).canon = []
  · exact ReturnWrites.of_empty empty windows
  obtain ⟨now, past, made, earlier, frame, strand, store, events, c, atEnd, passed,
    suffix, ran, point, reading, ends, given, leaves⟩ := ended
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

end Kernel.ReferentVersions
