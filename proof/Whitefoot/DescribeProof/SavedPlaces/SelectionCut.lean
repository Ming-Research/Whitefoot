module

public import Whitefoot.DescribeProof.Returns.PassedLocations
public import Whitefoot.DescribeProof.SavedPlaces.MapTypes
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

variable {I : ChapterInput} {S : State I.chapterSetting} {v : SValuation}
  {a : ArrivalAt I.chapterSetting} {x ev : String} {t : RefTarget} {p : Place} {el : MT}

/-- Only a separate formal version can need a second occupancy proof.
Ordinary roots use the actual map, not membership of a selected key. -/
theorem SelectionOrigin.layout (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v) (caps : Captured S v a)
    (bases : ∀ ty, S.tyOf ev = some ty → ∀ w, some w ∈
      [contentValue (evalAll I.chapterSetting v S) ev, ownedOf (rootContent S a t.root)] →
      ReadBase I.chapterSetting ty (some w) t.projection.isSome)
    (formal : (S.formal? t.root).isSome = true → ∀ q, LandsFrom t.projection (v.place t.root)
      (t.projection.bind (contentIn (evalAll I.chapterSetting v S))) p q →
      ((contentValue (evalAll I.chapterSetting v S) ev).bind (·.at? q)).isSome = true) :
    let parent := t.projection.bind (contentIn (evalAll I.chapterSetting v S))
    let cs := [contentValue (evalAll I.chapterSetting v S) ev, ownedOf (rootContent S a t.root)]
    NamesSelection S t x (v.place t.root) parent (S.tyOf ev) p el cs ∧
      ∀ q, LandsFrom t.projection (v.place t.root) parent p q → ∀ w, some w ∈ cs →
        (w.at? q).bind Owned.tag? = some 0 := by
  obtain ⟨ver, proj, there, has, member, y, set, ks, map, cap, ref, entry, names⟩ := origin
  have apart := capture_apart laws cover ver
  have view := root_storeView cover caps ver
  rw [proj] at apart view
  obtain ⟨_, _, _, _, _, _, ty, _, _, typed, _⟩ := names p List.mem_cons_self
  dsimp only
  rw [typed] at names ⊢
  refine NamesHeld.selected_of_bases (I := I) laws wf has member cap names ref entry apart
    (bases ty typed) (selection_present view there ?_)
  intro different
  apply formal
  cases h : S.formal? t.root with
  | none => exact absurd (ordinary_content cover ver h) different
  | some _ => rfl

/-- An argument retains its ordered keys and selectors. Its projected
slot checks come from the same valuation as the map's version. -/
theorem SelectionOrigin.argument {r : String} {keys : Prelude.KeySet} {selectors : List Place} {view : MT}
    (origin : SelectionOrigin S v a (S.canon r) t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v) (caps : Captured S v a)
    (read : contentIn (evalAll I.chapterSetting v S) (S.canon r) = some ((Sel.entries p keys).capture selectors))
    (href : (S.tyOf (S.canon r)).bind I.chapterSetting.referent = some view)
    (viewed : I.chapterSetting.entryElement view = some el) (elem : I.chapterSetting.element view = some el)
    (bases : ∀ ty, S.tyOf ev = some ty → ∀ w, some w ∈
      [contentValue (evalAll I.chapterSetting v S) ev, ownedOf (rootContent S a t.root)] →
      ReadBase I.chapterSetting ty (some w) t.projection.isSome)
    (formal : (S.formal? t.root).isSome = true → ∀ q, LandsFrom t.projection (v.place t.root)
      (t.projection.bind (contentIn (evalAll I.chapterSetting v S))) p q →
      ((contentValue (evalAll I.chapterSetting v S) ev).bind (·.at? q)).isSome = true) :
    Returns.ArgumentLocation S v r t ev := by
  have named := (origin.layout laws wf cover caps bases formal).1
  exact Returns.ArgumentLocation.of_selection laws cover origin.1 read named origin.2.1 href viewed elem

end Kernel.DescribeProof.SavedPlaces
