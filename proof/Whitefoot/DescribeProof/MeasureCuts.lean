import Whitefoot.DescribeProof.ReferentVersions.Headers
import Whitefoot.DescribeProof.ReferentVersions.Outer
import Whitefoot.DescribeProof.MeasureCalls
import Whitefoot.DescribeProof.MeasureRanges
import Whitefoot.DescribeProof.MeasureTransfers
import Whitefoot.DescribeProof.ReferentVersions.Stored
import Whitefoot.DescribeProof.ReferentVersions.Separation

/-! # Versions at the actual call and loop inputs -/

namespace Kernel.StateProof

open Kernel.StateProof.CallWrites ReferentVersions Growing Writes

variable {σ : StateSetting} {st : State σ} {v u : SValuation} {a b : ArrivalAt σ}
  {r : String} {d : FormalReads} {ty : σ.Ty} {e : RowEntry} {h : Held} {cut : Path} {z : Place}

/-- A path already allocated on both sides remains allocated.
Only the parents need to be present, so a vacant last slot is allowed. -/
theorem Mix.reaches {x y w : Owned} (mix : Mix x y w) (old : Reaches x cut) (actual : Reaches y cut) :
    Reaches w cut := by
  intro q i le
  obtain ⟨hp, t, ps, first, left⟩ := old q i le
  obtain ⟨hp', t', qs, second, right⟩ := actual q i le
  rcases mix.at q with eq | eq | ⟨o, a, m, ho, ha, hm, sub⟩
  · exact ⟨_, _, _, eq.trans first, left⟩
  · exact ⟨_, _, _, eq.trans second, right⟩
  obtain rfl := Option.some.inj (ho.symm.trans first)
  obtain rfl := Option.some.inj (ha.symm.trans second)
  cases sub with
  | left => exact ⟨_, _, _, hm, left⟩
  | right => exact ⟨_, _, _, hm, right⟩
  | parts _ _ _ header =>
    rcases header with same | same
    · cases same with
      | agg _ _ _ _ len => exact ⟨_, _, _, hm, len ▸ left⟩
    · cases same with
      | agg _ _ _ _ len => exact ⟨_, _, _, hm, len ▸ right⟩

variable {info : CallInfo σ} {old new : String}

/-- The region inputs supply only fresh names. Re-express the fold in
the pre-call frame where the arguments and row were selected. -/
theorem call_fold_at (wf : st.WellFormed = true)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info))
    (first : st.rootVer r = some old) (last : (callWritten σ st info).rootVer r = some new) :
    Became (PathAt st info v a.store r) (PathAt st info v a.store r) (rootContent st b r)
      (contentIn (evalAll σ u (callWritten σ st info)) new) (contentIn (evalAll σ v st) old) ∧
      OtherAt st info u a.store r = OtherAt st info v a.store r := by
  obtain ⟨o, root, _, mix⟩ := folded.ver r new last
  have eq := Option.some.inj (root.symm.trans first)
  subst o
  have same : evalAll σ u st = evalAll σ v st := by
    rw [supply]
    exact evalAll_supply v st _ newInputs_fresh
  have place : u.place = v.place := by subst u; rfl
  have sel : ∀ memo, RefTarget.selected u memo = RefTarget.selected v memo := by
    intro memo
    subst u
    rfl
  have held : ∀ root ref, heldWithin σ st u root ref = heldWithin σ st v root ref := by
    intro root ref
    unfold heldWithin
    rw [same, place]
  have rows : ∀ ref t row, rowPlaces σ st u a.store ref t row = rowPlaces σ st v a.store ref t row := by
    intro ref t row
    unfold rowPlaces
    simp only [sel, same, place, held]
  have paths : PathAt st info u a.store r = PathAt st info v a.store r := by
    funext q
    simp only [PathAt, PathsOf, pathOf, chosenTargets, rows, same, place, sel]
  have has := has_of_isVer ((Extend.wellFormed_iff.1 wf).rootsVer _ (mem_of_lookup _ root))
  have C := Same.of_kept wf folded.inv.wf.wellFormed folded.inv.rooted.adds.nodes u
  rw [paths, C.content _ has, same] at mix
  refine ⟨mix, ?_⟩
  funext p
  simp only [OtherAt, chosenTargets, rows, same, sel]

theorem call_region_at {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {old new : String} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (first : st.rootVer r = some old) (last : (callWritten σ st info).rootVer r = some new)
    (agree : AgreesAt a.store e h (contentValue (evalAll σ v st) old))
    (path : CutPath e h cut z) (apart : ∀ p, OtherAt st info u a.store r p → p.overlaps z = false) :
    (contentValue (evalAll σ u (callWritten σ st info)) new).bind (·.at? cut) = ownedAt b.store z := by
  obtain ⟨writes, others⟩ := call_fold_at wf supply folded first last
  obtain ⟨c, capture, picked⟩ := root_capture laws cover rooted returned.1 (mem_of_lookup _ first)
  have eq := Option.some.inj ((picked d formal).symm.trans cap)
  subst c
  rw [others] at apart
  have frame := call_cut_frame returned capture path.place apart
  rw [contentValue_eq] at agree ⊢
  rcases writes with ⟨none_, eq⟩ | ⟨_, eq⟩ | ⟨w, x, m, prev, input, value, mixed, layout⟩
  · rw [eq, agree cut z path]
    simpa [Place.below] using frame [] (fun q mem => absurd mem (none_ q))
  · rw [eq, capture.after]
    exact agrees_entry _ _ _ _ _ path
  · rw [prev] at agree
    rw [value]
    have actual := agrees_entry b.store e h cut z path
    rw [← capture.after, input] at actual
    exact AgreesAt.call_cut (old := w) (input := x) agree path actual mixed layout frame

theorem header_region_at {i : HeaderInfo} {nexts : List (State σ)} {s : State σ} {old now : String}
    {x y w : Owned} (arrived : ArrivesAtHeader σ st i nexts s a v)
    (inputs : HeaderInputs σ st i a v u) (kept : i.keptByNexts st nexts = true)
    (part : i.takesPart r = true) (overlay : r ∈ i.overlayRoots)
    (first : st.rootVer r = some old) (last : s.rootVer r = some now) (type : st.tyOf old = some ty)
    (node : (⟨HeaderSummary.versionName i r, .ver (.header old (i.placesOf r)
      (st.projectionOf r).isSome), ty⟩ : SNode σ) ∈ (headerSummaries st i).nodes)
    (partialRoot : (i.placesOf r).any ChangedPlace.whole = false)
    (listed : (i.placesOf r).any ChangedPlace.everyValue = false)
    (start : contentValue (evalAll σ v st) old = some x)
    (finish : contentValue (evalAll σ v s) now = some y)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (actual : captureContents a.store h = some w)
    (agree : AgreesAt a.store e h (some y)) (path : CutPath e h cut z)
    (left : Reaches x cut) (right : Reaches w cut) :
    (contentValue (evalAll σ u (headerSummaries st i)) (HeaderSummary.versionName i r)).bind
      (·.at? cut) = ownedAt a.store z := by
  have physical : rootContent st a r = some (.owned w) := by
    rw [rootContent, formal]
    simp only [cap, Option.bind_some, actual, Option.map_some]
  have change := header_input_differs arrived kept part first last type start finish
  obtain ⟨m, eq, laid, takes, room, mix⟩ :=
    header_overlay_at arrived inputs overlay first type node partialRoot listed start physical
  have atCut := agrees_entry a.store e h cut z path
  rw [actual] at atCut
  rw [contentValue, eq]
  exact agree.header_cut path atCut (HeaderPlaces.named_closed _ _ _) change laid takes room mix
    (mix.reaches left right) right

theorem completed_bases {later : List (Act σ)} (prior : ReferentVersionsAt st v a later) (cover : CoversUnder σ st a v) :
    PointValues.SingleBases st v ∧ VersionsTyped st v := by
  exact ⟨single_bases_of_read_base prior.bases, prior.versionsTyped cover⟩

variable {row : List RowEntry} {params : List (RootEntry σ.toRelSetting)}
  {result : RootEntry σ.toRelSetting}

/-- Only a changed region needs a fresh physical referent and typed cuts.
The paths are those selected before the call. -/
theorem call_version_at {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {old new : String} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (folded : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) (callWritten σ st info))
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (first : st.rootVer r = some old) (last : (callWritten σ st info).rootVer r = some new)
    (before : ValueAt σ row a.store r d ty h (contentValue (evalAll σ v st) old))
    (apart : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e h cut z → ∀ p, OtherAt st info u a.store r p → p.overlaps z = false)
    (range : d.mode.isSome = true → ∃ base es ks, h = .range base es ks)
    (changed : contentIn (evalAll σ u (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old →
      ReferentThere σ b.store ty h ∧ ∀ w, contentValue (evalAll σ v st) old = some w →
        ∀ p, PathAt st info v a.store r p → ∃ q, TypedCut σ row d ty h w b.store q ∧ q <+: p) :
    ValueAt σ row b.store r d ty h (contentValue (evalAll σ u (callWritten σ st info)) new) := by
  obtain ⟨writes, others⟩ := call_fold_at wf supply folded first last
  obtain ⟨c, capture, picked⟩ := root_capture laws cover rooted returned.1 (mem_of_lookup _ first)
  have eq := Option.some.inj ((picked d formal).symm.trans cap)
  subst c
  rw [others] at apart
  rw [contentValue_eq] at before changed ⊢
  apply before.called laws returned capture apart writes
  intro ne
  obtain ⟨there, paths⟩ := changed ne
  exact ⟨there, fun w atOld => CallCuts.of_paths range (paths w atOld)⟩

/-- The table node uses the same valuation as the region writes. -/
theorem stored_version_at {op name before : String} {k : Nat} {target : TableTarget}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) (returned : CallReturned σ st info v a b params result)
    (table : σ.rowOp info.callee = some op)
    (windows : ∀ t ∈ (tableCall st info op).targets, ∀ p q,
      t.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt a.store p)
    (member : (k, target) ∈ (tableCall st info op).windows)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (node : (callValued σ st info).node? name =
      some ⟨name, .ver (.stored before (tableCall st info op) k target), ty⟩)
    (value : ValueAt σ row b.store r d ty h (contentValue (evalAll σ u (callValued σ st info)) before))
    (under : ∀ p q, target.place v (evalAll σ v st) = some (p, q) → BelowCut row d h p q) :
    ValueAt σ row b.store r d ty h (contentValue (evalAll σ u (callValued σ st info)) name) := by
  have same := value.stored laws wf formed args returned table windows member supply node under
  rw [contentValue_eq, same, ← contentValue_eq]
  exact value

open HeaderPlaces

/-- At a partial header the selected symbolic input determines changes.
The physical capture supplies the values actually copied by the overlay. -/
theorem header_version_at {prior : Store} {i : HeaderInfo} {nexts : List (State σ)} {s : State σ} {old now : String}
    {x y w : Owned} (arrived : ArrivesAtHeader σ st i nexts s a v)
    (inputs : HeaderInputs σ st i a v u) (kept : i.keptByNexts st nexts = true)
    (part : i.takesPart r = true) (overlay : r ∈ i.overlayRoots)
    (first : st.rootVer r = some old) (last : s.rootVer r = some now) (type : st.tyOf old = some ty)
    (node : (⟨HeaderSummary.versionName i r, .ver (.header old (i.placesOf r)
      (st.projectionOf r).isSome), ty⟩ : SNode σ) ∈ (headerSummaries st i).nodes)
    (partialRoot : (i.placesOf r).any ChangedPlace.whole = false)
    (listed : (i.placesOf r).any ChangedPlace.everyValue = false)
    (start : contentValue (evalAll σ v st) old = some x)
    (finish : contentValue (evalAll σ v s) now = some y)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (actual : captureContents a.store h = some w)
    (before : ValueAt σ row prior r d ty h (some x))
    (incoming : ValueAt σ row a.store r d ty h (some y))
    (there : ReferentThere σ a.store ty h)
    (range : d.mode.isSome = true → ∃ base es ks, h = .range base es ks)
    (reach : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e h cut z → Reaches x cut ∧ Reaches w cut)
    (paths : ∀ m, contentValue (evalAll σ u (headerSummaries st i)) (HeaderSummary.versionName i r) = some m →
      ∀ p, HeaderChange (namedAt σ (i.placesOf r) (st.projectionOf r).isSome ty)
        (roomsAt σ (i.placesOf r) (st.projectionOf r).isSome ty) x m p →
        ∃ q, TypedCut σ row d ty h x a.store q ∧ q <+: p) :
    ValueAt σ row a.store r d ty h
      (contentValue (evalAll σ u (headerSummaries st i)) (HeaderSummary.versionName i r)) := by
  have physical : rootContent st a r = some (.owned w) := by
    rw [rootContent, formal]
    simp only [cap, Option.bind_some, actual, Option.map_some]
  have change := header_input_differs arrived kept part first last type start finish
  obtain ⟨m, eq, laid, takes, room, mix⟩ :=
    header_overlay_at arrived inputs overlay first type node partialRoot listed start physical
  have value : contentValue (evalAll σ u (headerSummaries st i)) (HeaderSummary.versionName i r) = some m := by
    rw [contentValue, eq]
  obtain ⟨cuts, plan⟩ := CallCuts.of_paths range (paths m value)
  rw [value]
  apply before.header arrived.1 incoming actual there (named_closed _ _ _) change laid takes room mix _ plan
  intro e mem cat param cut z path
  obtain ⟨left, right⟩ := reach e mem cat param cut z path
  exact ⟨mix.reaches left right, right⟩

/-- Read a complete single capture directly, before measure closure. -/
theorem version_read_at {s : Store} {ver y : String} {path : SPath} {x : Owned}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (version : ValueAt σ row s r d ty h (contentValue (evalAll σ v st) ver))
    (single : d.mode.isSome = false) (type : st.tyOf ver = some ty)
    (read : Bounds.ReadsAt st ver path y) (value : contentIn (evalAll σ v st) y = some (.owned x)) :
    ∃ target, Holds1 st v y x target ∧ typedHeld σ (.owned x) target = true := by
  have base := version.base
  rw [single] at base
  exact reads_at_typed laws wf read type base value

end Kernel.StateProof
