module

public import Whitefoot.DescribeProof.ReferentVersions.RowBase
public import Whitefoot.DescribeProof.Returns.PassedLocations
public import Whitefoot.DescribeProof.SavedPlaces.MapTypes
public import Whitefoot.DescribeProof.SavedPlaces.ObservedMap
public import Whitefoot.DescribeProof.SavedPlaces.StoreView

/-! # The map behind a selected reference at a covered cut [PRE-1, STATE-5]

Keep the original map reference even when the captured list is empty.
The version and store need not hold equal maps.
-/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.SavedInput

/-- Evidence inherited from the map operand when forming a selection. -/
def SelectionOrigin {σ : StateSetting} (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (x : String) (t : RefTarget) (p : Place) (el : σ.Ty) (ev : String) : Prop :=
  let memo := evalAll σ v S
  S.rootVer t.root = some ev ∧ S.projectionOf t.root = t.projection ∧
  (ownedAt a.store p).isSome = true ∧ S.has x = true ∧ t ∈ S.targetsOf S.nodes.length x ∧
  ∃ y set ks map, t.capture = .entries y set ∧
    (S.tyOf y).bind σ.referent = some map ∧ entryTy σ map = some el ∧
    NamesHeld σ (S.locationsOf t y) t.root t.projection (v.place t.root)
      (t.projection.bind (contentIn memo)) (S.tyOf ev) (S.tyOf y) (.ref p ks)
      [contentValue memo ev, ownedOf (rootContent S a t.root)]

/-- What remains to check for a formal root. The naming witness
already gives content at the empty path, even for a partial version. -/
structure FormalSelection {σ : StateSetting} (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (t : RefTarget) (p : Place) (ev : String) (d : FormalReads) : Prop where
  captured : contentIn (evalAll σ v S) d.capture = a.capture d
  bases : ∀ ty, S.tyOf ev = some ty → ∀ w, some w ∈
    [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a t.root)] →
    ReadBase σ ty (some w) t.projection.isSome
  below : contentValue (evalAll σ v S) ev ≠ ownedOf (rootContent S a t.root) →
    ∀ q, q ≠ [] → LandsFrom t.projection (v.place t.root)
    (t.projection.bind (contentIn (evalAll σ v S))) p q →
    ((contentValue (evalAll σ v S) ev).bind (·.at? q)).isSome = true

/-- The store base comes from the actual referent. When the version
is the store view, the same typing proof covers both contents. -/
theorem SelectionOrigin.of_referent {σ : StateSetting} {S : State σ} {v : SValuation}
    {a : ArrivalAt σ} {x ev : String} {t : RefTarget} {p : Place} {el : σ.Ty} {d : FormalReads}
    (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (caps : Captured S v a)
    (formal : S.formal? t.root = some d)
    (there : ∀ c ty, a.capture d = some c → S.tyOf ev = some ty → ReferentThere σ a.store ty c)
    (partialBase : contentValue (evalAll σ v S) ev ≠ ownedOf (rootContent S a t.root) →
      ∀ ty, S.tyOf ev = some ty → ReadBase σ ty (contentValue (evalAll σ v S) ev) d.mode.isSome)
    (below : contentValue (evalAll σ v S) ev ≠ ownedOf (rootContent S a t.root) →
      ∀ q, q ≠ [] → LandsFrom t.projection (v.place t.root) (t.projection.bind (contentIn (evalAll σ v S))) p q →
      ((contentValue (evalAll σ v S) ev).bind (·.at? q)).isSome = true) :
    FormalSelection S v a t p ev d := by
  have mem : (t.root, ev) ∈ S.roots := mem_of_lookup _ origin.1
  have captured := caps _ _ _ mem formal
  refine ⟨captured, ?_, below⟩
  intro ty typed w hw
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (t.root, ev) mem
  dsimp only at agree
  have current := versionOf_of_agreement laws agree
  unfold VersionOf at current
  rw [formal] at current
  obtain ⟨c, u, read, type, held, _⟩ := current
  rw [show u = ty from Option.some.inj (type.symm.trans typed)] at held
  have actual := captured.symm.trans read
  have store := ReferentVersions.there_typed (a := a) (d := d) held (there c _ actual typed)
  have mode : t.projection.isSome = d.mode.isSome := by
    rw [← origin.2.1, projection_of_formal formal]
    cases d.mode <;> rfl
  rw [mode]
  have atStore : ReadBase σ ty (ownedOf (rootContent S a t.root)) d.mode.isSome := by
    unfold rootContent
    rw [formal]
    dsimp only
    rw [actual, Option.bind_some]
    cases eq : captureContents a.store c <;> rw [eq] at store <;> exact store
  rcases List.mem_cons.1 hw with eq | rest
  · rw [eq]
    by_cases same : contentValue (evalAll σ v S) ev = ownedOf (rootContent S a t.root)
    · rw [same]
      exact atStore
    exact partialBase same ty typed
  rw [List.mem_singleton.1 rest]
  exact atStore

open ReferentVersions in
/-- Paths beyond the captured range slot need a comparable write or a
value observation. A whole observation includes each captured slot. -/
def MapPathCovered {σ : StateSetting} (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (row : List RowEntry) (d : FormalReads) (t : RefTarget) (p : Place) (ty : σ.Ty) (c : Held) : Prop :=
  ∀ q, q ≠ [] → LandsFrom t.projection (v.place t.root)
    (t.projection.bind (contentIn (evalAll σ v S))) p q →
    (t.projection.isSome = true → ∀ i, q ≠ [i]) →
      AlongCut row d c q ∨ ObservedAlong S v a d ty c q ∨
      [] ∈ d.regions σ (frozenIndex S a.entry (evalAll σ v S) d) false

open ReferentVersions in
/-- In a partial version a map at a projected slot uses slot occupancy.
A deeper map can lie on either side of the write along its path. -/
theorem SelectionOrigin.formal_from_row {σ : StateSetting} {S : State σ} {v : SValuation}
    {a : ArrivalAt σ} {x ev : String} {t : RefTarget} {p : Place} {el ty : σ.Ty} {d : FormalReads}
    {row : List RowEntry} {c : Held} {alive : String → Prop}
    (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (caps : Captured S v a)
    (formal : S.formal? t.root = some d) (capture : a.capture d = some c)
    (typed : S.tyOf ev = some ty) (there : ReferentThere σ a.store ty c)
    (tracked : Tracked row alive t.root d)
    (value : ValueAt σ row alive a.store t.root d ty c (contentValue (evalAll σ v S) ev))
    (under : contentValue (evalAll σ v S) ev ≠ ownedOf (rootContent S a t.root) →
      MapPathCovered S v a row d t p ty c) :
    FormalSelection S v a t p ev d := by
  refine origin.of_referent laws cover caps formal ?_ ?_ ?_
  · intro h u actual type
    rw [Option.some.inj (actual.symm.trans capture), Option.some.inj (type.symm.trans typed)]
    exact there
  · intro _ u type
    rw [Option.some.inj (type.symm.trans typed)]
    exact value.base tracked
  intro different q nonempty lands
  by_cases deeper : t.projection.isSome = true → ∀ i, q ≠ [i]
  · have view := root_storeView cover caps origin.1
    rw [origin.2.1] at view
    have phys := landed_content lands a.store
    rw [← view] at phys
    unfold rootContent at phys
    rw [formal] at phys
    dsimp only at phys
    rw [capture, Option.bind_some] at phys
    have actual : ((captureContents a.store c).bind (·.at? q)).isSome = true := by
      cases eq : captureContents a.store c <;> rw [eq] at phys <;>
        exact (congrArg Option.isSome phys).trans origin.2.2.1
    rcases under different q nonempty lands deeper with ⟨e, mem, cat, param, cut, z, path, along⟩ | seen
    · exact (value.compared e mem cat param).present path along actual
    have read := (caps _ _ _ (mem_of_lookup _ origin.1) formal).trans capture
    have obs : ObservedAlong S v a d ty c q := by
      rcases seen with obs | whole
      · exact obs
      apply ObservedAlong.whole whole formal origin.2.1 read lands
      intro mode
      have base := value.base tracked
      rw [ReadBase, mode, ite_eq_left rfl] at base
      obtain ⟨el, _, he, _⟩ := base
      exact ⟨el, he⟩
    exact obs.present laws cover origin.1 formal read typed there (value.base tracked) actual
  obtain ⟨projected, short⟩ := Classical.not_imp.mp deeper
  obtain ⟨i, single⟩ := Classical.not_forall.mp short
  have one : q = [i] := Classical.byContradiction single
  obtain ⟨name, proj⟩ := Option.isSome_iff_exists.mp projected
  obtain ⟨f, hf, _, eq⟩ := projection_formal (origin.2.1.trans proj)
  have same : f = d := Option.some.inj (hf.symm.trans formal)
  subst f
  have read := (caps _ _ _ (mem_of_lookup _ origin.1) formal).trans capture
  rw [proj] at lands
  obtain ⟨b, es, ks, j, z, tail, parent, slot, path, _⟩ := lands
  rw [eq, Option.bind_some, read] at parent
  have index := (List.cons.inj (one.symm.trans path)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, names⟩ := origin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, all⟩ := names p List.mem_cons_self
  obtain ⟨w, found, _⟩ := all _ List.mem_cons_self
  rw [one, index, found, Option.bind_some]
  exact value.filled tracked b es ks (Option.some.inj parent) j z slot w found

open ReferentVersions in
/-- Use the parameter comparison at the incoming valuation. The store
witness is indexed by the entry type, even when a join renamed the version. -/
theorem SelectionOrigin.formal_of_values {σ : StateSetting} {S : State σ} {v : SValuation}
    {a : ArrivalAt σ} {x ev : String} {t : RefTarget} {p : Place} {el : σ.Ty} {d : FormalReads}
    {row : List RowEntry} {alive : String → Prop}
    (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (caps : Captured S v a)
    (formal : S.formal? t.root = some d)
    (values : AtFormals S v (ValueAt σ row alive a.store))
    (tracked : Tracked row alive t.root d)
    (stored : ∀ ty c, S.tyOf (entryVerName t.root) = some ty →
      contentIn (evalAll σ v S) d.capture = some c →
      Tracked row alive t.root d → ReferentThere σ a.store ty c)
    (under : contentValue (evalAll σ v S) ev ≠ ownedOf (rootContent S a t.root) →
      ∀ ty c, S.tyOf (entryVerName t.root) = some ty → contentIn (evalAll σ v S) d.capture = some c →
      MapPathCovered S v a row d t p ty c) :
    FormalSelection S v a t p ev d := by
  obtain ⟨ver, ty, c, root, entry, read, value⟩ := values t.root d formal
  rw [Option.some.inj (root.symm.trans origin.1)] at value
  have mem : (t.root, ev) ∈ S.roots := mem_of_lookup _ origin.1
  have capture := (caps _ _ _ mem formal).symm.trans read
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (t.root, ev) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, u, parts⟩ := Iterations.formalParts_of laws agree
  have typed := parts.verTy.trans (parts.entryTy.symm.trans entry)
  exact origin.formal_from_row laws cover caps formal capture typed (stored ty c entry read tracked)
    tracked value (fun diff => under diff ty c entry read)

variable {I : ChapterInput} {S : State I.chapterSetting} {v : SValuation}
  {a : ArrivalAt I.chapterSetting} {x ev : String} {t : RefTarget} {p : Place} {el : MT}

/-- Only a separate formal version can need a second occupancy proof.
Ordinary roots use the actual map, not membership of a selected key. -/
theorem SelectionOrigin.layout (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d) :
    let parent := t.projection.bind (contentIn (evalAll I.chapterSetting v S))
    let cs := [contentValue (evalAll I.chapterSetting v S) ev, ownedOf (rootContent S a t.root)]
    NamesSelection S t x (v.place t.root) parent (S.tyOf ev) p el cs ∧
      ∀ q, LandsFrom t.projection (v.place t.root) parent p q → ∀ w, some w ∈ cs →
        (w.at? q).bind Owned.tag? = some 0 := by
  obtain ⟨ver, proj, there, has, member, y, set, ks, map, cap, ref, entry, names⟩ := origin
  have apart := capture_apart laws cover ver
  have view := root_storeView_at cover (fun d h => (formal d h).captured) ver
  rw [proj] at apart view
  obtain ⟨_, _, _, _, _, _, ty, _, _, typed, _, _, all⟩ := names p List.mem_cons_self
  dsimp only
  rw [typed] at names ⊢
  refine NamesHeld.selected_of_bases (I := I) laws wf has member cap names ref entry apart
    ?_ (selection_present view there ?_)
  · intro w mem
    cases h : S.formal? t.root with
    | none =>
      rw [← proj]
      exact ordinary_base cover ver h typed mem
    | some d => exact (formal d h).bases ty typed w mem
  intro different q lands
  cases h : S.formal? t.root with
  | none => exact absurd (ordinary_content cover ver h) different
  | some d =>
    by_cases empty : q = []
    · obtain ⟨w, found, _⟩ := all _ List.mem_cons_self
      rw [empty, found, Option.bind_some, Writes.at_nil]
      rfl
    exact (formal d h).below different q empty lands

/-- An argument retains its ordered keys and selectors. Its projected
slot checks come from the same valuation as the map's version. -/
theorem SelectionOrigin.argument {r : String} {keys : Prelude.KeySet} {selectors : List Place} {view : MT}
    (origin : SelectionOrigin S v a (S.canon r) t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v)
    (read : contentIn (evalAll I.chapterSetting v S) (S.canon r) = some ((Sel.entries p keys).capture selectors))
    (href : (S.tyOf (S.canon r)).bind I.chapterSetting.referent = some view)
    (viewed : I.chapterSetting.entryElement view = some el) (elem : I.chapterSetting.element view = some el)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d) :
    Returns.ArgumentLocation S v r t ev := by
  have named := (origin.layout laws wf cover formal).1
  exact Returns.ArgumentLocation.of_selection laws cover origin.1 read named origin.2.1 href viewed elem

/-- For a local map the argument check follows at the covered cut
without any formal version or call-table comparison. -/
theorem SelectionOrigin.ordinary_within {r : String} {keys : Prelude.KeySet} {selectors : List Place} {view : MT}
    (origin : SelectionOrigin S v a (S.canon r) t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v) (localRoot : S.formal? t.root = none)
    (read : contentIn (evalAll I.chapterSetting v S) (S.canon r) = some ((Sel.entries p keys).capture selectors))
    (href : (S.tyOf (S.canon r)).bind I.chapterSetting.referent = some view)
    (viewed : I.chapterSetting.entryElement view = some el) (elem : I.chapterSetting.element view = some el) :
    Returns.SourceWithin S v (S.writeSource (S.locationsOf t) t.root (S.canon r)) ev := by
  have loc := origin.argument laws wf cover read href viewed elem (by
    intro d h
    rw [localRoot] at h
    cases h)
  exact loc.within laws wf

end Kernel.DescribeProof.SavedPlaces
