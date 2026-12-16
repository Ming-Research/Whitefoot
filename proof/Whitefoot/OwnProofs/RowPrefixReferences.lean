import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.SuffixOverlap

/-!
# Part L4, block D, part 5c4c3. References before each access

The induction runs over machine cuts. A newly installed reference uses the
facts at its formation cut, which can precede the write that installs it.
-/

namespace Kernel
namespace RowPrefixReferencesProof

private theorem setRoot_held {s : Store} {act : ActId} {r : Root} {value : Option Held}
    (old : heldWellFormed s act = true)
    (new : ∀ h, value = some h → passedOutside act (r, h) = true ∧ rangeHeldOk (r, h) = true) :
    heldWellFormed (s.setRoot r value) act = true := by
  have both : ∀ pair ∈ s.roots, passedOutside act pair = true ∧ rangeHeldOk pair = true := by
    obtain ⟨outside, ranges⟩ := Bool.and_eq_true_iff.mp old
    exact fun pair mem => ⟨List.all_eq_true.mp outside pair mem, List.all_eq_true.mp ranges pair mem⟩
  have keep : ∀ pair ∈ (s.setRoot r value).roots,
      passedOutside act pair = true ∧ rangeHeldOk pair = true := by
    intro pair mem
    cases value with
    | none => exact both pair (List.mem_filter.mp mem).1
    | some h =>
      change pair ∈ (r, h) :: s.roots.filter (·.1 != r) at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact new h rfl
      · exact both pair (List.mem_filter.mp rest).1
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun p h => (keep p h).1,
    List.all_eq_true.mpr fun p h => (keep p h).2⟩

private theorem put_held {s t : Store} {act : ActId} {p : Place} {value : Option Held}
    (write : s.put p value = some t) (old : heldWellFormed s act = true)
    (new : ∀ h, p.path = [] → value = some h →
      passedOutside act (p.root, h) = true ∧ rangeHeldOk (p.root, h) = true) :
    heldWellFormed t act = true := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at write
    cases write
    exact setRoot_held old fun h he => new h rfl he
  | cons i rest =>
    simp only [Store.put] at write
    split at write <;> try contradiction
    all_goals
      obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp write
      subst t
      apply setRoot_held old
      intro h eq
      cases eq
      cases r <;> simp [passedOutside, rangeHeldOk, Held.targets, Held.base]

private theorem put_other {s t : Store} {p : Place} {value : Option Held} {r : Root}
    (write : s.put p value = some t) (other : r ≠ p.root) : t.root? r = s.root? r := by
  obtain ⟨q, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at write
    cases write
    exact Store.root?_setRoot_other _ _ other
  | cons i rest =>
    simp only [Store.put] at write
    split at write <;> try contradiction
    all_goals
      obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp write
      subst t
      exact Store.root?_setRoot_other _ _ other

private theorem distinct_of_nodup {es : List Place} (h : es.Nodup) : distinctPlaces es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    have absent : es.contains e = false := by
      cases hc : es.contains e with
      | false => rfl
      | true => exact (fresh (List.contains_iff_mem.mp hc)).elim
    simp [distinctPlaces, absent, ih rest]

private theorem range_ok {r : Root} {b : Place} {es : List Place}
    (slots : SlotsOf b es) (distinct : es.Nodup) : rangeHeldOk (r, .range b es) = true := by
  simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun e he => ?_, distinct_of_nodup distinct⟩
  obtain ⟨i, rfl⟩ := slots e he
  cases b
  simp [Place.below]

private theorem walk_shape {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s : Store}
    (cells : LawfulCells tc) (held : rangesWellFormed s = true) (steps : List (StepR Ty))
    (injective : ∀ step ∈ steps, step.selectsElems = true → step.injectiveIn tc = true)
    {start : Option Sel} {sel : Sel} (siblings : SibsO start) (distinct : NodupO start)
    (walk : steps.foldl (fun o k => o.bind fun z => formationStep tc val s z k) start = some sel) :
    SibsO (some sel) ∧ NodupO (some sel) := by
  induction steps generalizing start with
  | nil => cases walk; exact ⟨siblings, distinct⟩
  | cons step steps ih =>
    simp only [List.foldl_cons] at walk
    cases start with
    | none => rw [Option.bind_none, ov_formation_none] at walk; contradiction
    | some first =>
      simp only [Option.bind_some] at walk
      cases he : formationStep tc val s first step with
      | none => rw [he, ov_formation_none] at walk; contradiction
      | some next =>
        rw [he] at walk
        obtain ⟨eq, ok⟩ := formation_ok he
        have hs := ov_sibs_step (tc := tc) (val := val) held siblings step
        have hn := ov_nodup_step cells held distinct (injective step (by simp)) ok
        rw [eq] at hs hn
        exact ih (fun k hk => injective k (List.mem_cons_of_mem _ hk)) hs hn walk

private theorem held_selection_shape {s : Store} {r : Root} {sel : Sel}
    (held : rangesWellFormed s = true) (selected : (s.root? r).bind Held.sel? = some sel) :
    SibsO (some sel) ∧ NodupO (some sel) := by
  cases hr : s.root? r with
  | none => simp [hr] at selected
  | some h =>
    cases h with
    | owned => simp [hr, Held.sel?] at selected
    | ref p =>
      have eq : sel = .one p := by simpa [hr, Held.sel?] using selected.symm
      subst sel
      exact ⟨trivial, trivial⟩
    | range b es =>
      have eq : sel = .elems b es := by simpa [hr, Held.sel?] using selected.symm
      subst sel
      exact ov_root_range held hr

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty}

private theorem formation_checks (clean : formationRejection c a p = none) :
    namesPart p = false ∧ rangeRejection c a p = none ∧ selectorRejection c p = none := by
  unfold formationRejection at clean
  split at clean <;> try contradiction
  next =>
    rename_i access
    have parts : namesPart p = false := by
      cases he : namesPart p with
      | false => rfl
      | true => simp [accessRejection, he] at access
    split at clean <;> try contradiction
    split at clean <;> try contradiction
    exact ⟨parts, by assumption, clean⟩

private theorem selector_injective (law : LawfulCells c.tc) (parts : namesPart p = false)
    (ranges : rangeRejection c a p = none) (selectors : selectorRejection c p = none) :
    ∀ k ∈ (writtenSteps c p).2, k.selectsElems = true → k.injectiveIn c.tc = true := by
  intro k mem selects
  have inPlace : k ∈ p.steps := by
    unfold writtenSteps at mem
    split at mem <;> simp_all
  obtain ⟨i, atStep⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp atStep).1
  unfold rangeRejection at ranges
  have range := List.findSome?_eq_none_iff.mp ranges i (List.mem_range.mpr lt)
  unfold selectorRejection at selectors
  have selector := List.findSome?_eq_none_iff.mp selectors k mem
  cases k <;> try contradiction
  case part t w =>
    exact (Bool.false_ne_true (parts.symm.trans (List.any_eq_true.mpr ⟨_, inPlace, rfl⟩))).elim
  case range t lo hi =>
    apply law.2.2.1 t
    intro none
    simp [atStep, none] at range
  case page t i =>
    apply law.2.2.2.1 t
    by_contra! h
    simp [h] at selector
  case segment t i =>
    have h : c.tc.segmented t = true := by
      cases hs : c.tc.segmented t <;> simp_all
    exact (law.2.2.2.2.1 t h).1
  case segAll t =>
    have h : c.tc.segmented t = true := by
      cases hs : c.tc.segmented t <;> simp_all
    exact (law.2.2.2.2.1 t h).1

private theorem formation_shape {val : Valuation} {s : Store} {act : ActId}
    {refs : List (String × Option Sel)} {sel : Sel}
    (cells : LawfulCells c.tc) (held : rangesWellFormed s = true)
    (known : ∀ name result, refs.lookup name = some result → SibsO result ∧ NodupO result)
    (injective : ∀ k ∈ (writtenSteps c p).2, k.selectsElems = true → k.injectiveIn c.tc = true)
    (formed : resolveFormation c val s act refs p = some sel) : SibsO (some sel) ∧ NodupO (some sel) := by
  have direct (noHolder : holderOf c p = none)
      (walk : p.steps.foldl (fun o k => o.bind fun z => formationStep c.tc val s z k)
        (rootSel s act p.root) = some sel) : SibsO (some sel) ∧ NodupO (some sel) := by
    have written : (writtenSteps c p).2 = p.steps := by simp [writtenSteps, noHolder]
    obtain ⟨sib, distinct⟩ := ov_root_sibs held p.root (act := act)
    exact walk_shape cells held p.steps (written ▸ injective) sib distinct walk
  unfold resolveFormation resolvePlaceWith at formed
  dsimp only at formed
  split at formed
  · rename_i name rest hr hs
    split at formed
    · rename_i href
      have written : (writtenSteps c p).2 = rest := by simp [writtenSteps, holderOf, hr, hs, href]
      have wf : ∀ k ∈ rest, k.selectsElems = true → k.injectiveIn c.tc = true := written ▸ injective
      cases lookup : refs.lookup name with
      | some found =>
        rw [lookup] at formed
        exact walk_shape cells held rest wf (known name found lookup).1 (known name found lookup).2 formed
      | none =>
        rw [lookup] at formed
        cases hs' : (s.root? (.binding act name)).bind Held.sel? with
        | none => rw [hs', ov_formation_none] at formed; contradiction
        | some init =>
          rw [hs'] at formed
          obtain ⟨sib, distinct⟩ := held_selection_shape held hs'
          exact walk_shape cells held rest wf sib distinct formed
    · rename_i href
      exact direct (by simp [holderOf, hr, hs, href]) formed
  · exact direct (by unfold holderOf; split <;> simp_all) formed

end

end RowPrefixReferencesProof
end Kernel
