module

public import Whitefoot.OwnProofs.RowComparison

/-!
# Separation at an end take's window

A reference survives where the window cannot be a proper prefix of it, or
where it is apart from the filled part. In the second case the walks here
stop at the window, so they also protect a surviving range's base when its
selection is empty.
-/

@[expose] public section


namespace Kernel.RowPop
open Joins RowComparison

variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation}
  {entry now : Store} {act : ActId} {G : TargetMap} {q : Place} {y : Sel}
  {window holder : Loc Ty} {t : Ty}

private theorem singleton_walk {w : Sel} (h : (Sel.one q).IsPrefix w) : w = .one q := by
  cases w with
  | one p => exact congrArg Sel.one (show q = p from h).symm
  | elems b es => contradiction

private theorem singleton_encloses (p : Place) :
    Encloses (some (.one p)) (Sel.one p).places (Sel.one p).base? := by
  refine ⟨?_, by simp [Sel.base?]⟩
  intro w hw _
  have eq : w = p := by simpa [Sel.places] using hw
  subst w
  exact .of_mem (ov_mem_one.mpr rfl) (ov_covers_refl _)

private theorem measure_separates {pr : Query Ty → Bool} {tc : TypeCells Ty}
    {p : RPlace Ty} {ss : List (StepR Ty)} {same : Bool}
    (parts : PartFree ss) (sep : judgeSteps tc pr p ss [.part t .filled] same = .disjoint) :
    ∃ i tail, ss = .measure i :: tail ∧ i < Layout.slots := by
  cases ss with
  | nil => simp [judgeSteps] at sep
  | cons step rest =>
    have separated : stepJudge tc pr p step (.part t .filled) = .separates := by
      cases h : stepJudge tc pr p step (.part t .filled) <;> cases rest <;> cases same <;>
        simp [judgeSteps, h] at sep ⊢
    unfold stepJudge at separated
    split at separated
    · contradiction
    split at separated
    · contradiction
    split at separated
    · contradiction
    cases step <;> try contradiction
    case part => exact (parts _ _ List.mem_cons_self).elim
    case measure i _ _ _ =>
      have hi : i < Layout.slots := by
        by_cases h : i < Layout.slots
        · exact h
        · simp [StepR.clearOf, StepR.isSlot, h] at separated
      exact ⟨i, rest, rfl, hi⟩

private theorem walk_noProper (f : Facts c.tc c.proves val entry now act)
    {p : RPlace Ty} {o : Option Sel} {as bs : List (StepR Ty)} {same : Bool}
    (sep : judgeSteps c.tc c.proves p as (bs ++ [.part t .filled]) same = .disjoint)
    (sibs : SibsO o) (distinct : p.elemsDistinct c.tc = true → NodupO o)
    (aok : OkFrom c.tc val now o as) (bok : OkFrom c.tc val now o bs)
    (resolved : ∀ i ∈ as, i ≠ .deref) (parts : PartFree as)
    (holds : EnclosesIn now (as.foldl (ovStep c.tc val now) o) y.places y.base?)
    (atWindow : bs.foldl (ovStep c.tc val now) o = some (.one q))
    (clear : ∀ i < Layout.slots, ¬ Encloses (some (.one (q.below [i]))) y.places y.base?) :
    NoProper (.one q) y := by
  rcases ov_besidePrefix f.cells f.answers f.ranges sep sibs distinct aok bok with
    beside | ⟨sameWalk, base, same', rest⟩
  · obtain ⟨u, hu⟩ := present holds
    rw [hu] at holds
    rw [hu, atWindow] at beside
    exact noProper (beside_under (apart_of_walk beside).swap (singleton_encloses q) holds.outside)
  · have sub : as.drop bs.length ⊆ as := by
      intro a ha
      simpa only [List.take_append_drop] using List.mem_append_right (as.take bs.length) ha
    obtain ⟨i, tail, steps, hi⟩ := measure_separates (parts.subset sub) rest
    have noDeref : ∀ a ∈ tail, a ≠ .deref := fun a ha =>
      resolved a (sub (by rw [steps]; exact List.mem_cons_of_mem _ ha))
    rw [sameWalk, atWindow, steps, List.foldl_cons] at holds
    exact (clear i hi (enclosed_prefix tail (some (.one (q.below [i]))) noDeref holds).outside).elim

private theorem appended_cut (hx : Selected c.tc val now act G window (.one q))
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name)) :
    AtComparedCut c.tc val entry now act (window.known.extend [.part t .filled]) (.one q) := by
  obtain ⟨u, hu⟩ := present hx.cut.facts.2.1
  refine ⟨window, ?_, ?_, .inr ⟨t, rfl⟩⟩
  · simpa [RPlace.hasDeref] using show StepR.deref ∉ window.known.steps from fun h => hx.resolved _ h rfl
  · rw [lookups_hold (formation_lookups roots _ hu)]
    exact hx.holds

private theorem known_noProper (f : Facts c.tc c.proves val entry now act)
    (comp : CompareAt c val entry now act)
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    {p w : RPlace Ty} (hx : Cut c.tc val now act p y)
    (hw : Selected c.tc val now act G (.path w) (.one q)) (parts : PartFree p.steps)
    (sep : judge c.tc c.proves p (w.extend [.part t .filled]) = .disjoint)
    (clear : ∀ i < Layout.slots, ¬ Encloses (some (.one (q.below [i]))) y.places y.base?) :
    NoProper (.one q) y := by
  unfold judge at sep
  split at sep
  · rename_i hroot
    have root : p.root = w.root := beq_iff_eq.mp hroot
    obtain ⟨hd, held, aok⟩ := hx.facts
    obtain ⟨_, _, bok⟩ := hw.cut.facts
    obtain ⟨walk, atWindow, captured⟩ := hw.exactPath
    have eq := singleton_walk (Sel.matchesCapture_prefix captured)
    rw [eq, ov_conc_fold, ← root] at atWindow
    rw [ov_conc_fold] at held
    change OkFrom c.tc val now (rootSel now act w.root) w.steps at bok
    rw [← root] at bok
    have start := ov_root_sibs (act := act) f.ranges p.root
    exact walk_noProper f sep start.1 (fun _ => start.2) aok bok hd parts held atWindow clear
  · rename_i hroot
    by_cases structural : rootsApartFor p (w.extend [.part t .filled]) = true
    · have same : rootsApartFor p w = true := by
        simpa [rootsApartFor, RPlace.hasDeref, RPlace.extend] using structural
      have sep' : judge c.tc c.proves p w = .disjoint := by
        change ¬(p.root == w.root) = true at hroot
        simp only [judge, ite_eq_right hroot, same, ite_true]
      exact noProper (swap (f.disjoint hx hw.cut sep'))
    · have apart : c.proves (.apart p (w.extend [.part t .filled])) = true := by
        cases h : c.proves (.apart p (w.extend [.part t .filled])) <;> simp [structural, h] at sep ⊢
      exact noProper (comp.1 _ _ y (.one q) apart (hx.comparedAt roots) (appended_cut hw roots)).swap.beside

private theorem suffix_noProper (f : Facts c.tc c.proves val entry now act)
    {a b : RPlace Ty} {id : Nat × String} {ss ts : List (StepR Ty)} {crossed crossed' : PathCrossings}
    (hh : (.cover a id ss crossed : Loc Ty).selectsUnder c.tc val now act G y)
    (hw : (.cover b id ts crossed' : Loc Ty).selectsUnder c.tc val now act G (.one q))
    (parts : PartFree ss) (sep : judgeSteps c.tc c.proves a ss (ts ++ [.part t .filled]) true = .disjoint)
    (clear : ∀ i < Layout.slots, ¬ Encloses (some (.one (q.below [i]))) y.places y.base?) :
    NoProper (.one q) y := by
  obtain ⟨hd, start, hs, wf, u, home, captured⟩ := hh.2.2
  obtain ⟨_, start', hs', _, v, win, capture⟩ := hw.2.2
  have eq : start' = start := Option.some.inj (hs'.symm.trans hs)
  subst start'
  have veq := singleton_walk (Sel.matchesCapture_prefix capture)
  subst v
  obtain ⟨ha, aok⟩ := ov_stepsFrom home (shaped home)
  obtain ⟨hb, bok⟩ := ov_stepsFrom win (shaped win)
  have startOK : SibsO (some start) ∧ NodupO (some start) := by
    cases start with
    | one => exact ⟨trivial, trivial⟩
    | elems base slots => exact ov_range_ok (r := base.root) (keys := []) wf
  have py := Sel.matchesCapture_prefix captured
  have enclosed : EnclosesIn now (some u) y.places y.base? := by
    refine ⟨?_, ?_⟩
    · intro v hv
      exact .inl (.of_mem (py.places_subset hv) (ov_covers_refl _))
    · intro base hbase
      have hb' : u.base? = some base := py.base_eq.symm.trans hbase
      cases u with
      | one => cases hb'
      | elems anchor es => cases hb'; exact .inr ⟨_, es, rfl, rfl, rfl⟩
  rw [← ha] at enclosed
  exact walk_noProper f sep startOK.1 (fun _ => startOK.2) aok bok
    (fun a mem eq => hd (eq ▸ mem)) parts enclosed hb clear

/-- The window itself can remain a target. Proper descendants and range
bases at or below the window are excluded. -/
theorem noProper_of_survival (f : Facts c.tc c.proves val entry now act)
    (comp : CompareAt c val entry now act)
    (roots : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    (hw : window.selectsUnder c.tc val now act G (.one q))
    (hh : holder.selectsUnder c.tc val now act G y)
    (knownParts : PartFree holder.known.steps)
    (suffixParts : SuffixPartFree holder)
    (survives : mayProperPrefixAt c window holder = false ∨
      overlapsLoc c.tc c.proves holder (window.extend [.part t .filled]) = false)
    (clear : ∀ i < Layout.slots, ¬ Encloses (some (.one (q.below [i]))) y.places y.base?) :
    NoProper (.one q) y := by
  rcases survives with notBelow | sep
  · exact (comp.2 _ _ _ _ _ hw hh).1 notBelow
  have unchanged (h : overlapsLoc c.tc c.proves holder window = false) : NoProper (.one q) y :=
    noProper (swap ((comp.2 _ _ _ _ _ hh hw).2.2 h))
  cases holder with
  | path p =>
    cases window with
    | path w =>
      exact known_noProper (t := t) (p := p) f comp roots (selected hh).cut (selected hw) knownParts
        (by simpa [overlapsLoc, judgeLoc, Loc.extend] using sep) clear
    | cover w id ts _ => exact unchanged (by simpa [overlapsLoc, judgeLoc, Loc.extend] using sep)
  | cover p id ss _ =>
    cases window with
    | path w =>
      have cut : separatedBefore c.tc c.proves p (w.extend [.part t .filled]) = true := by
        cases h : separatedBefore c.tc c.proves p (w.extend [.part t .filled]) <;>
          simp [overlapsLoc, judgeLoc, Loc.extend, h] at sep ⊢
      have len : (w.extend [.part t .filled]).steps.length = w.steps.length + 1 := by
        simp [RPlace.extend]
      by_cases h : p.steps.length ≤ w.steps.length
      · have same : separatedBefore c.tc c.proves p w = true := by
          simpa [separatedBefore, len, Nat.min_eq_left h, Nat.min_eq_left (show p.steps.length ≤ w.steps.length + 1 by omega),
            RPlace.take, RPlace.extend, RPlace.hasDeref, List.contains_append, List.take_append_of_le_length h] using cut
        exact unchanged (by simp [overlapsLoc, judgeLoc, same])
      · have hlen : w.steps.length + 1 ≤ p.steps.length := by omega
        have sep' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cut).2
        rw [len, Nat.min_eq_right hlen] at sep'
        have whole : (w.extend [.part t .filled]).take (w.steps.length + 1) = w.extend [.part t .filled] := by
          simp only [RPlace.take, RPlace.extend]
          rw [List.take_of_length_le (by simp)]
        rw [whole] at sep'
        have parts := knownParts.subset (show (p.take (w.steps.length + 1)).steps ⊆ p.steps from
          (show p.steps.take (w.steps.length + 1) <+: p.steps from ⟨_, List.take_append_drop _ _⟩).subset)
        exact known_noProper (t := t) f comp roots ((selected hh).shorten _) (selected hw) parts sep' clear
    | cover w id' ts _ =>
      by_cases h : id = id'
      · subst id'
        exact suffix_noProper (t := t) f hh hw suffixParts (by simpa [overlapsLoc, judgeLoc, Loc.extend] using sep) clear
      · exact unchanged (by simpa [overlapsLoc, judgeLoc, Loc.extend, h] using sep)

end Kernel.RowPop
