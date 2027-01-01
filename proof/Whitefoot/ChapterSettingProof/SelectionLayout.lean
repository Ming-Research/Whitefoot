module

public import Whitefoot.ChapterSettingProof.OwnSteps
public import Whitefoot.ChapterSettingProof.Values
public import Whitefoot.StateProof.Header.SelectionOverlay

/-! # The slot table of a typed map [PRE-1, STATE-5]

A check of the selected elements gives no information about an empty
selection. Read the parent and table from the map's own fit instead.
-/

@[expose] public section

namespace Kernel.ChapterInput

variable {I : ChapterInput}

/-- A typed map has the map tag and a sparse value table, even if
there are no occupied slots. -/
theorem typed_entry_layout {ty el : MT} {w : Owned}
    (entry : entryTy I.chapterSetting ty = some el)
    (typed : I.chapterSetting.typed w ty = true) :
    w.tag? = some 0 ∧ ∃ s, w.at? [Layout.slots] = some (.keyed s) := by
  cases ty with
  | ref | unread => cases typed
  | owned t =>
    change (if I.cells.keyed t then (I.cells.elem t).map MT.owned else none) = some el at entry
    split at entry
    · next keyed =>
      obtain ⟨e, elem, _⟩ := Option.map_eq_some_iff.1 entry
      obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp (elem_open (I := I) elem)
      have proper := proper_of_typed (I := I) (t := t) (w := w) typed
      have fit : fitsF I.cells (w.size + 1) t w [] = true := typed
      cases w with
      | keyed | int | float | unit | handle => simp [fitsF, np, nh] at fit
      | agg heap tag ps =>
        simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true,
          ↓reduceIte, Bool.and_eq_true, elem, keyed] at fit
        obtain ⟨_, body⟩ := fit
        unfold ChapterInput.proper at proper
        simp only [elem, Bool.and_eq_true, beq_iff_eq] at proper
        obtain ⟨⟨rfl, _⟩, _⟩ := proper
        split at body
        · exact ⟨rfl, _, rfl⟩
        · cases body
    · cases entry

/-- Both facts refer to the same parent at the end of the path.
The parent may be nested below a projected range. -/
theorem typed_entry_at {ty el : MT} {w : Owned} {q : Path}
    (entry : entryTy I.chapterSetting ty = some el)
    (atMap : ∃ m, w.at? q = some m ∧ I.chapterSetting.typed m ty = true) :
    (w.at? q).bind Owned.tag? = some 0 ∧
      ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s) := by
  obtain ⟨m, found, typed⟩ := atMap
  rw [rel_at?_append, found]
  exact typed_entry_layout (I := I) entry typed

end Kernel.ChapterInput

namespace Kernel.StateProof.SavedInput

open HeaderPlaces

/-- A typed lookup in each of the two contents supplies both the
sparse slot needed at formation and the tag used on a back edge. -/
theorem NamesHeld.selected_typed {I : ChapterInput} {S : State I.chapterSetting}
    {x y set : String} {t : RefTarget} {base : Option Place} {parent : Option Held}
    {p : Place} {ks : List Place} {ty refTy : Option MT} {cs : List (Option Owned)} {map el : MT}
    (wf : S.WellFormed = true) (hx : S.has x = true) (ht : t ∈ S.targetsOf S.nodes.length x)
    (cap : t.capture = .entries y set)
    (n : NamesHeld I.chapterSetting (S.locationsOf t y) t.root t.projection base parent ty refTy (.ref p ks) cs)
    (referent : refTy.bind I.chapterSetting.referent = some map)
    (entry : entryTy I.chapterSetting map = some el)
    (maps : ∀ q, LandsFrom t.projection base parent p q → ∀ w, some w ∈ cs →
      ∃ m, w.at? q = some m ∧ I.chapterSetting.typed m map = true) :
    NamesSelection S t x base parent ty p el cs ∧
      ∀ q, LandsFrom t.projection base parent p q → ∀ w, some w ∈ cs →
        (w.at? q).bind Owned.tag? = some 0 := by
  have layout := fun q path w mem => ChapterInput.typed_entry_at (I := I) entry (maps q path w mem)
  exact ⟨NamesHeld.selected wf hx ht cap n referent entry (fun q path w mem => (layout q path w mem).2),
    fun q path w mem => (layout q path w mem).1⟩

end Kernel.StateProof.SavedInput
