import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.RangeLength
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
    (position : x.atEvent pre e sa) : ∃ post, d.node.evs = pre ++ e :: post ∧
    sa ∈ evAccesses d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input) pre.length e := by
  obtain ⟨post, left, right, events, accesses, _⟩ := position
  rw [← (d.capturePositions pre).2.2.1, accesses]
  exact ⟨post, events, by simp⟩

private theorem local_location {x : RowAccess d} {pre : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} (position : x.atEvent pre e sa)
    {name : String} (localRoot : x.access.place.root = .binding d.f.act name) :
    ∃ l ∈ sa.locs, sa.kind = x.access.kind ∧ l.root = .binding name := by
  have covered := nodeAccessesUnderRow (node_at d) d.reached.1.2.2.2.2.2.1
  have allowed := List.all_eq_true.mp covered sa (List.mem_of_getElem? (x.static_at position))
  have matchAccess := (x.positions.2 pre e sa position).2.1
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
  obtain ⟨pre, e, sa, position⟩ := x.positions.1
  obtain ⟨post, events, mem⟩ := event_access position
  obtain ⟨l, lmem, kind, root⟩ := local_location position eq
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

private theorem advance_other {r : StrandReach} {row next : Row P} {s t : Store}
    {access : Access} {records : List RowEvent} {root : Root}
    (advance : RowAdvance r row s access records next t) (other : root ≠ access.place.root) :
    t.root? root = s.root? root := by
  cases advance with
  | read => rfl
  | consume _ _ _ write | write _ _ write => exact put_other write other
  | claim _ _ _ _ write =>
    split at write
    · cases write; rfl
    · exact put_other write other

private theorem entry_selection (d : RowContext C P Ty) (x : RowAccess d)
    (before : ∀ name, rootSel x.before d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) :
    ∀ name, rootSel x.after d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  intro name
  have keep : x.after.root? (.binding d.f.act (entryName name)) =
      x.before.root? (.binding d.f.act (entryName name)) := by
    cases h : x.access.writes with
    | true => exact advance_other x.advance (Ne.symm (not_entry h name))
    | false =>
      have isRead : x.access.kind = .read := by simpa [Access.writes] using h
      rcases x with ⟨row, s, prior, acc, added, next, t, path, adv, rest⟩
      cases adv <;> simp_all
  unfold rootSel
  rw [keep]
  exact before name

private def Facts (d : RowContext C P Ty) (s : Store) : Prop :=
  (∀ name, rootSel s d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) ∧
  heldWellFormed s d.f.act = true

private abbrev Earlier (d : RowContext C P Ty) (n : Nat) :=
  ∀ j ≤ n, ∀ s, d.snapshot j = some s → Facts d s

private theorem entry_facts (d : RowContext C P Ty) : Facts d d.m.store := by
  have h := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at h
  exact ⟨fun _ => rfl, h.1.2.2⟩

private theorem capture_formation {pre : List (Ev Ty)} {e : Ev Ty} {name : String} {s : Store}
    {sel : Sel} {reads : List (Nat × Place)}
    (formed : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre)
      (d.snapshot (d.captures pre).accesses) e name = some (s, sel, reads)) :
    ∃ p, e.formedPlace d.context name = some p ∧ d.snapshot (d.captures pre).accesses = some s ∧
      resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel := by
  unfold captureSelection at formed
  obtain ⟨snap, hs, formed⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨p, hp, formed⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨selection, hr, formed⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨observed, _, formed⟩ := Option.bind_eq_some_iff.mp formed
  have same : (snap, selection, observed) = (s, sel, reads) := Option.some.inj formed
  cases same
  exact ⟨p, hp, hs, hr⟩

private theorem returned_shape {s : Store} {act : ActId} {val : Valuation}
    {c : Ctx Ty} {refs : List (String × Option Sel)} {p : RPlace Ty} {v i : Nat} {sel : Sel}
    (formed : resolveFormation c val s act refs (p.extend [.payload v i]) = some sel) :
    SibsO (some sel) ∧ NodupO (some sel) := by
  unfold resolveFormation at formed
  rw [resolve_final_step _ _ _ _ _ _ _ (by decide)] at formed
  obtain ⟨base, _, step⟩ := Option.bind_eq_some_iff.mp formed
  unfold formationStep at step
  split at step <;> try contradiction
  cases base <;> simp [selStep] at step
  cases step
  exact ⟨trivial, trivial⟩

private theorem source_formation_shape {pre post : List (Ev Ty)} {e : Ev Ty} {name : String} {s : Store}
    {sel : Sel} {reads : List (Nat × Place)}
    (events : d.node.evs = pre ++ e :: post) (held : rangesWellFormed s = true)
    (formed : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre)
      (d.snapshot (d.captures pre).accesses) e name = some (s, sel, reads))
    (known : ∀ name result, (d.captures pre).refs.lookup name = some result → SibsO result ∧ NodupO result) :
    SibsO (some sel) ∧ NodupO (some sel) := by
  obtain ⟨p, place, _, selection⟩ := capture_formation formed
  have clean := event_not_rejected d.reached.1.1 (node_at d) pre e post events
  rw [← (d.capturePositions pre).2.2.1] at clean
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ := d.reached.1
  have useFormation (good : formationRejection d.context (d.captures pre).input p = none) :
      SibsO (some sel) ∧ NodupO (some sel) := by
    obtain ⟨parts, ranges, selectors⟩ := formation_checks good
    exact formation_shape cells held known (selector_injective cells parts ranges selectors) selection
  cases e <;> try contradiction
  case formRef r q =>
    simp only [Ev.formedPlace] at place
    split at place <;> try contradiction
    cases place
    apply useFormation
    simp only [evStep, formRef] at clean
    split at clean <;> first | contradiction | assumption
  case formRange r q lo hi =>
    simp only [Ev.formedPlace] at place
    split at place <;> try contradiction
    simp only [evStep, formRange] at clean
    cases hty : d.context.body.placeTy d.context.tc q with
    | none => simp [hty] at place
    | some ty =>
      rw [hty, Option.map_some] at place
      cases place
      apply useFormation
      rw [hty] at clean
      unfold formRef at clean
      split at clean <;> first | contradiction | assumption
  case selectRef q v binders =>
    simp only [Ev.formedPlace] at place
    cases h : binders.find? (·.1 == name) with
    | none => simp [h] at place
    | some pair =>
      simp only [h, Option.map_some, Option.some.injEq] at place
      subst p
      exact returned_shape selection

private theorem lookup_shape {caps : List (RefCapture Ty)}
    (good : ∀ b ∈ caps, ∀ s sel reads, b.formed = some (s, sel, reads) → SibsO (some sel) ∧ NodupO (some sel))
    (name : String) (result : Option Sel)
    (lookup : (caps.map (fun b => (b.name, b.formed.map fun (_, sel, _) => sel))).lookup name = some result) :
    SibsO result ∧ NodupO result := by
  induction caps with
  | nil => cases lookup
  | cons b rest ih =>
    simp only [List.map_cons, List.lookup] at lookup
    split at lookup
    · cases lookup
      cases h : b.formed with
      | none => exact ⟨trivial, trivial⟩
      | some data =>
        obtain ⟨s, sel, reads⟩ := data
        exact good b (by simp) s sel reads h
    · exact ih (fun b hb => good b (List.mem_cons_of_mem _ hb)) lookup

private theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : List α) : motive xs := by
  have rev (ys : List α) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => rw [List.reverse_cons]; exact snoc _ y ih
  simpa using rev xs.reverse

private theorem captures_shape (pre : List (Ev Ty)) (prefix : pre <+: d.node.evs) {n : Nat}
    (bound : (d.captures pre).accesses ≤ n) (earlier : Earlier d n) :
    ∀ b ∈ (d.captures pre).rev, ∀ s sel reads, b.formed = some (s, sel, reads) → SibsO (some sel) ∧ NodupO (some sel) := by
  induction pre using snoc_induction with
  | nil => simp [RowContext.captures, capturesThrough]
  | snoc pre e ih =>
    obtain ⟨post, events⟩ := prefix
    rw [List.append_assoc, List.singleton_append] at events
    have fold : d.captures (pre ++ [e]) =
        captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot (d.captures pre) e := by
      simp [RowContext.captures, capturesThrough, List.foldl_append]
    have atStart : (d.captures pre).accesses ≤ n :=
      Nat.le_trans (Nat.le_add_right _ _) (by simpa only [fold, captureEvent] using bound)
    have old := ih ⟨e :: post, events⟩ atStart
    intro b mem s sel reads formed
    rw [fold] at mem
    simp only [captureEvent, List.mem_append, List.mem_reverse, List.mem_map] at mem
    rcases mem with ⟨name, member, eq⟩ | oldCapture
    · obtain rfl := eq
      have notEmpty : e.boundRefs.isEmpty = false := by
        cases h : e.boundRefs <;> simp_all
      simp only [notEmpty, Bool.false_eq_true, ↓reduceIte] at formed
      obtain ⟨_, _, snap, _⟩ := capture_formation (d := d) formed
      have ranges := (Bool.and_eq_true_iff.mp (earlier _ atStart s snap).2).2
      exact source_formation_shape events ranges formed (lookup_shape old)
    · exact old b oldCapture s sel reads formed

private theorem name_not_special {name : String} (written : machineName name = false) :
    isEntryName name = false ∧ isArgName name = false := by
  have noDollar : name.startsWith "$" = false := (Bool.or_eq_false_iff.mp written).1
  have absent (cs : List Char) (h : name.toList = '$' :: cs) : False := by
    have yes : name.startsWith "$" = true := String.startsWith_string_iff.mpr ⟨cs, by simpa using h⟩
    rw [yes] at noDollar
    cases noDollar
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    have pref := beq_iff_eq.mp yes
    cases h : name.toList with
    | nil => simp [h] at pref
    | cons ch cs =>
      rw [h] at pref
      have eq : ch = '$' := by simpa using (congrArg List.head? pref)
      exact absent cs (eq ▸ h)
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨rest, h⟩ := String.startsWith_string_iff.mp yes
    exact absent (['a', 'r', 'g'] ++ rest) (by simpa using h)

private theorem source_record {x : RowAccess d} {pre post : List (Ev Ty)} {e : Ev Ty} {i : Nat}
    {name : String} {ts : List Place} {base : Option Place}
    (events : d.node.evs = pre ++ e :: post) (binder : e.boundRefs[i]? = some name)
    (source : x.sourceAt pre e i name ts base) (earlier : Earlier d (RowEvent.accesses x.prior).length) :
    (isEntryName name = false ∧ isArgName name = false) ∧
    ∀ sel, recordSel ts base = some sel → SibsO (some sel) ∧ NodupO (some sel) := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have eventMem : e ∈ d.node.evs := by simp [events]
  have written := ReleaseOwners.event_names names (List.mem_of_getElem? d.body) d.node
    (List.mem_of_getElem? d.atNode) e eventMem name (by
      have mem := List.mem_of_getElem? binder
      cases e <;> simp_all [Ev.boundRefs, Ev.names])
  refine ⟨name_not_special written, ?_⟩
  obtain ⟨le, count, _, s, sel, reads, snap, formation, selection⟩ := source
  have atStart : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length := by omega
  intro q eq
  rw [selection] at eq
  cases eq
  have ranges := (Bool.and_eq_true_iff.mp (earlier _ atStart s snap).2).2
  have old := captures_shape pre ⟨e :: post, events⟩ atStart earlier
  exact source_formation_shape events ranges formation (lookup_shape old)

private theorem facts_at_cuts (d : RowContext C P Ty)
    (step : ∀ x : RowAccess d, Earlier d (RowEvent.accesses x.prior).length → Facts d x.after) :
    ∀ n ≤ (RowEvent.accesses d.events).length, ∀ s, d.snapshot n = some s → Facts d s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bound s snapshot
    cases n with
    | zero =>
      change some d.m.store = some s at snapshot
      cases snapshot
      exact entry_facts d
    | succ n =>
      obtain ⟨x, count⟩ := d.access_at n bound
      have known : Earlier d (RowEvent.accesses x.prior).length := by
        intro j le t cut
        rw [count] at le
        exact ih j (Nat.lt_succ_of_le le) (Nat.le_trans le (Nat.le_trans (Nat.le_succ n) bound)) t cut
      have next := after_cut x
      rw [count, snapshot] at next
      cases next
      exact step x known

end

end RowPrefixReferencesProof
end Kernel
