import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.ReleaseOwners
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
    simpa [distinctPlaces, ih rest] using fresh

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
  cases hn : refToRefRejection c p <;> simp only [hn] at clean
  case some => contradiction
  cases ha : accessRejection c a p <;> simp only [ha] at clean
  case some => contradiction
  have parts : namesPart p = false := by
    cases he : namesPart p with
    | false => rfl
    | true => simp [accessRejection, he] at ha
  cases hp : payloadRejection c (resolve a p) p <;> simp only [hp] at clean
  case some => contradiction
  cases hr : rangeRejection c a p <;> simp only [hr] at clean
  case some => contradiction
  exact ⟨parts, rfl, clean⟩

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
    by_cases h : 0 < c.tc.pageSize t
    · exact h
    · simp [h] at selector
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

private theorem entry_outside {s : Store} {act : ActId} {name : String}
    (outside : passedRefsOutside s act = true) {ts : List Place} {base : Option Place}
    (enclosed : Joins.Encloses (rootSel s act (.refParam name)) ts base) :
    ts.all (outsideAct act) = true ∧ (base.all (outsideAct act)) = true := by
  have both : ∀ q, Joins.UnderBase (rootSel s act (.refParam name)) q → outsideAct act q = true := by
    intro q under
    cases hs : s.root? (.binding act (entryName name)) with
    | none =>
      rcases under with ⟨p, mem, _⟩ | ⟨es, eq⟩ <;> simp [rootSel, hs, ovPlaces] at *
    | some h =>
      have ok := List.all_eq_true.mp outside _ (ov_root?_mem hs)
      simp only [passedOutside, beq_self_eq_true, Bool.not_true, Bool.false_or, ov_isEntryName,
        Bool.true_or, Bool.and_eq_true] at ok
      rcases under with ⟨p, hp, covers⟩ | ⟨es, he⟩
      · have mem : p ∈ h.targets.getD [] := by
          cases h <;> simpa [rootSel, hs, ovPlaces, Sel.places, Held.targets] using hp
        have hq := List.all_eq_true.mp ok.1 p mem
        unfold outsideAct
        rw [(ov_covers_iff.mp covers).1]
        exact hq
      · cases h <;> simp [rootSel, hs] at he
        case range b ps =>
          obtain ⟨rfl, _⟩ := he
          exact ok.2
  refine ⟨List.all_eq_true.mpr fun q hq => both q (.inl (enclosed.1 q hq)), ?_⟩
  cases hb : base with
  | none => rfl
  | some q => exact both q (enclosed.2 _ hb)

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}

private theorem node_at (d : RowContext C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  simp only [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, Option.bind_some, id, d.atNode]
  rfl

private theorem event_access {x : RowAccess d} {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (at : x.atEvent pre e sa) : ∃ post, d.node.evs = pre ++ e :: post ∧
    sa ∈ evAccesses d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input) pre.length e := by
  obtain ⟨post, left, right, events, accesses, _⟩ := at
  rw [← (d.capturePositions pre).2.2.1, accesses]
  exact ⟨post, events, by simp⟩

private theorem local_location {x : RowAccess d} {pre : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} (at : x.atEvent pre e sa)
    {name : String} (localRoot : x.access.place.root = .binding d.f.act name) :
    ∃ l ∈ sa.locs, sa.kind = x.access.kind ∧ l.root = .binding name := by
  have covered := nodeAccessesUnderRow (node_at d) d.reached.1.2.2.2.2.2.1
  have allowed := List.all_eq_true.mp covered sa (List.mem_of_getElem? (x.static_at at))
  have matchAccess := (x.positions.2 pre e sa at).2.1
  simp only [accessMatches, Bool.and_eq_true] at matchAccess
  obtain ⟨⟨⟨kind, _⟩, _⟩, locations⟩ := matchAccess
  obtain ⟨l, mem, locHolds⟩ := List.any_eq_true.mp locations
  have concrete := (Bool.and_eq_true_iff.mp locHolds).1
  have hrow := List.all_eq_true.mp allowed l mem
  have noDeref : ∀ s ∈ l.known.steps, s ≠ .deref := by
    have h := (Bool.and_eq_true_iff.mp hrow).1
    intro s hs eq
    subst s
    simp [RPlace.hasDeref] at h
    exact h hs
  let s := formationStore d.m.store x.before d.f.act l.known.root
  have hsel : ∃ q ∈ selPlaces d.R.tc (d.R.val d.m d.f) s d.f.act l.known, q.covers x.access.place = true := by
    cases l with
    | path p => exact ⟨_, List.contains_iff_mem.mp concrete, ov_covers_refl _⟩
    | cover => exact List.any_eq_true.mp concrete
  obtain ⟨q, hq, cover⟩ := hsel
  rw [ov_selPlaces, ov_conc_fold] at hq
  obtain ⟨r, hr, ancestor⟩ := ov_fold_covers_nd _ noDeref _ q hq
  have actual : r.root = .binding d.f.act name :=
    (ov_covers_iff.mp (ov_covers_trans ancestor cover)).1.symm.trans localRoot
  rw [Joins.known_root] at hr
  refine ⟨l, mem, (beq_iff_eq.mp kind).symm, ?_⟩
  cases hl : l.root with
  | binding binder =>
    rw [hl] at hr
    rw [ov_mem_one.mp hr] at actual
    exact congrArg SRoot.binding (Root.binding.inj actual).2
  | constant binder =>
    rw [hl] at hr
    rw [ov_mem_one.mp hr] at actual
    cases actual
  | state binder =>
    simp only [hl, rootSel] at hr
    split at hr
    · rw [ov_mem_one.mp hr] at actual
      cases actual
    · exact (ov_mem_none hr).elim
  | refParam binder =>
    rw [hl] at hr
    have hroot : rootSel (formationStore d.m.store x.before d.f.act (.refParam binder)) d.f.act (.refParam binder) =
        rootSel d.m.store d.f.act (.refParam binder) := by
      simp only [rootSel, formationStore, Store.root?_setRoot_self]
    change r ∈ ovPlaces (rootSel s d.f.act (.refParam binder)) at hr
    rw [show s = formationStore d.m.store x.before d.f.act (.refParam binder) by simp [s, Joins.known_root, hl], hroot] at hr
    have allHeld := d.agrees
    simp only [frameAgrees, Bool.and_eq_true] at allHeld
    have outside := (Bool.and_eq_true_iff.mp allHeld.1.2.2).1
    cases get : d.m.store.root? (.binding d.f.act (entryName binder)) with
    | none => simp [rootSel, get, ovPlaces] at hr
    | some v =>
      have tm : r ∈ v.targets.getD [] := by
        cases v <;> simpa [rootSel, get, ovPlaces, Held.targets, Sel.places] using hr
      exact (ov_entry_outside outside binder get r tm name actual).elim

private theorem not_entry {x : RowAccess d} (writes : x.access.writes = true) (name : String) :
    x.access.place.root ≠ .binding d.f.act (entryName name) := by
  intro eq
  obtain ⟨pre, e, sa, at⟩ := x.positions.1
  obtain ⟨post, events, mem⟩ := event_access at
  obtain ⟨l, lmem, kind, root⟩ := local_location at eq
  have allowed : sa.kind != .read := by simpa [kind, Access.writes] using writes
  cases hs : sa.kind with
  | write => exact (ReleaseOwners.ordinary_write_names d events mem hs lmem).1 name root
  | consume => exact ReleaseOwners.ordinary_consume_names d events mem hs lmem name root
  | read => simp [hs] at allowed

private theorem after_cut (x : RowAccess d) :
    d.snapshot ((RowEvent.accesses x.prior).length + 1) = some x.after := by
  have append : RowEvent.accesses (x.prior ++ x.added) = RowEvent.accesses x.prior ++ [x.access] := by
    rw [← x.advance.one_access]
    exact List.filterMap_append
  have he := (RowPrefix.step x.path x.advance).storeBefore
  simpa only [append, List.length_append, List.length_singleton] using he

end

end RowPrefixReferencesProof
end Kernel
