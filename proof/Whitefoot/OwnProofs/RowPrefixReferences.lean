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
      cases r <;> simp [passedOutside, rangeHeldOk, Held.targets, Held.support, Held.base,
        Held.selectors, RefSupport.places]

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

theorem distinct_of_nodup {es : List Place} (h : es.Nodup) : distinctPlaces es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    simpa [distinctPlaces, ih rest] using fresh

private theorem range_ok {r : Root} {b : RunBase} {es ks : List Place}
    (slots : SlotsOf b es) (distinct : es.Nodup) : rangeHeldOk (r, .range b es ks) = true := by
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
    | ref p _ =>
      have eq : sel = .one p := by simpa [hr, Held.sel?] using selected.symm
      subst sel
      exact ⟨trivial, trivial⟩
    | range b es _ =>
      have eq : sel = .elems b es := by simpa [hr, Held.sel?] using selected.symm
      subst sel
      exact ov_root_range held hr

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty}

theorem formation_checks (clean : formationRejection c a p = none) :
    namesPart p = false ∧ rangeRejection c a p = none ∧ selectorRejection c p = none := by
  unfold formationRejection at clean
  cases hn : refToRefRejection c p <;> simp only [hn] at clean
  case some => contradiction
  cases ha : accessRejection c a p <;> simp only [ha] at clean
  case some => contradiction
  have parts : namesPart p = false := by
    cases he : namesPart p with
    | false => rfl
    | true => simp [accessRejection, placeRejection, he] at ha
  cases hp : payloadRejection c (resolve a p) p <;> simp only [hp] at clean
  case some => contradiction
  cases hr : rangeRejection c a p <;> simp only [hr] at clean
  case some => contradiction
  cases hs : selectorRejection c p <;> simp [hs] at clean
  exact ⟨parts, rfl, rfl⟩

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
  case keys => rfl

omit [DecidableEq Ty] in
/-- An entries selection adds its key-set step after the written steps
of its map. -/
private theorem written_keys (m : RPlace Ty) (i : Sym) :
    (writtenSteps c (m.extend [.keys i])).2 = (writtenSteps c m).2 ++ [.keys i] := by
  obtain ⟨root, ss⟩ := m
  cases ss with
  | nil => cases root <;> simp [writtenSteps, holderOf, RPlace.extend]
  | cons s rest =>
    cases root with
    | binding r =>
      cases s <;> cases h : c.body.isRef r <;> simp [writtenSteps, holderOf, RPlace.extend, h]
    | refParam r => simp [writtenSteps, holderOf, RPlace.extend]
    | constant r => simp [writtenSteps, holderOf, RPlace.extend]
    | state r => simp [writtenSteps, holderOf, RPlace.extend]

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
    (outside : passedRefsOutside s act = true) {ts : List Place} {base : Option RunBase}
    (enclosed : Joins.Encloses (rootSel s act (.refParam name)) ts base) :
    ts.all (outsideAct act) = true ∧ (base.all (fun b => outsideAct act b.toPlace)) = true := by
  have away : ∀ r : Root, (∀ n, r ≠ .binding act n) → ∀ path, outsideAct act ⟨r, path⟩ = true := by
    intro r ne path
    cases r with
    | binding a n =>
      simp only [outsideAct, bne_iff_ne]
      rintro rfl
      exact ne n rfl
    | _ => rfl
  have places : ∀ q, Joins.Under (rootSel s act (.refParam name)) q → outsideAct act q = true := by
    intro q under
    obtain ⟨p, hp, covers⟩ := under.reach
    have ok := ov_root_ok outside (.refParam name) p hp
    rw [← (ov_covers_iff.mp covers).1] at ok
    exact away q.root ok q.path
  refine ⟨List.all_eq_true.mpr fun q hq => places q (enclosed.1 q hq), ?_⟩
  cases hb : base with
  | none => rfl
  | some q =>
    rcases enclosed.2 _ hb with under | ⟨es, eq⟩
    · exact places q under
    · exact away q.root (RowComparison.root_base outside (.refParam name) eq) q.path

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}

private theorem event_access {x : RowAccess d.toRowRun} {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (position : x.atEvent pre e sa) : ∃ post, d.node.evs = pre ++ e :: post ∧
    sa ∈ evAccesses d.widths d.context (pre.foldl (fun a ev => (evStep d.context a ev).1) d.input) pre.length e := by
  obtain ⟨post, left, right, events, accesses, _⟩ := position
  rw [← (d.capturePositions pre).2.2.1, accesses]
  exact ⟨post, events, by simp⟩

private theorem local_location {x : RowAccess d.toRowRun} {pre : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} (position : x.atEvent pre e sa)
    {name : String} (localRoot : x.access.place.root = .binding d.f.act name) :
    ∃ l ∈ sa.locs, sa.kind = x.access.kind ∧ l.root = .binding name := by
  have covered := d.accessesUnderRow d.reached.1.2.2.2.2.2.1
  have allowed := List.all_eq_true.mp covered sa (List.mem_of_getElem? (x.static_at position))
  have matchAccess := (x.positions.2 pre e sa position).2.1
  simp only [accessMatches, Bool.and_eq_true] at matchAccess
  obtain ⟨⟨⟨kind, _⟩, _⟩, locations⟩ := matchAccess
  obtain ⟨l, mem, locHolds⟩ := List.any_eq_true.mp locations
  have concrete := (Bool.and_eq_true_iff.mp locHolds).1
  have hrow := List.all_eq_true.mp allowed l mem
  let s := formationStore d.m.store x.before d.f.act l.known.root
  obtain ⟨r, hr, cover⟩ := rootCovers (by simpa using (Bool.and_eq_true_iff.mp hrow).1) concrete
  have actual : r.root = .binding d.f.act name :=
    (ov_covers_iff.mp cover).1.symm.trans localRoot
  rw [Joins.known_root] at hr
  refine ⟨l, mem, (beq_iff_eq.mp kind).symm, ?_⟩
  cases hl : l.root with
  | binding binder =>
    rw [hl] at hr
    rw [ov_reach_one.mp hr] at actual
    exact congrArg SRoot.binding (Root.binding.inj actual).2
  | constant binder =>
    rw [hl] at hr
    rw [ov_reach_one.mp hr] at actual
    cases actual
  | state binder =>
    simp only [hl, rootSel] at hr
    split at hr
    · rw [ov_reach_one.mp hr] at actual
      cases actual
    · exact (ov_reach_none hr).elim
  | refParam binder =>
    rw [hl] at hr
    have hroot : rootSel (formationStore d.m.store x.before d.f.act (.refParam binder)) d.f.act (.refParam binder) =
        rootSel d.m.store d.f.act (.refParam binder) := by
      simp only [rootSel, formationStore, Store.root?_setRoot_self]
    rw [hroot] at hr
    have allHeld := d.agrees
    simp only [frameAgrees, Bool.and_eq_true] at allHeld
    have outside := (Bool.and_eq_true_iff.mp allHeld.1.2.2).1
    exact (ov_root_ok outside (.refParam binder) r hr name actual).elim

private theorem not_entry {x : RowAccess d.toRowRun} (writes : x.access.writes = true) (name : String) :
    x.access.place.root ≠ .binding d.f.act (entryName name) := by
  intro eq
  obtain ⟨pre, e, sa, position⟩ := x.positions.1
  obtain ⟨post, events, mem⟩ := event_access position
  obtain ⟨l, lmem, kind, root⟩ := local_location position eq
  have allowed : sa.kind != .read := by simpa [kind, Access.writes] using writes
  cases hs : sa.kind with
  | write => exact ReleaseOwners.ordinary_write_names d.toRowRun events mem hs lmem name root
  | consume => exact ReleaseOwners.ordinary_consume_names d.toRowRun events mem hs lmem name root
  | read => simp [hs] at allowed

private theorem after_cut (x : RowAccess d.toRowRun) :
    d.snapshot ((RowEvent.accesses x.prior).length + 1) = some x.after := by
  have append : RowEvent.accesses (x.prior ++ x.added) = RowEvent.accesses x.prior ++ [x.access] := by
    rw [← x.advance.one_access]
    exact List.filterMap_append
  have he := (RowPrefix.step x.path x.advance).storeBefore (point := d.f.point)
  simpa only [RowRun.snapshot, append, List.length_append, List.length_singleton] using he

theorem advance_other {r : StrandReach} {row next : Row P} {s t : Store}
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

/-- An access leaves the binding that holds what a parameter was passed. -/
theorem entry_binding (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (name : String) :
    x.after.root? (.binding d.f.act (entryName name)) = x.before.root? (.binding d.f.act (entryName name)) := by
  cases h : x.access.writes with
  | true => exact advance_other x.advance (Ne.symm (not_entry h name))
  | false =>
    have isRead : x.access.kind = .read := by simpa [Access.writes] using h
    rcases x with ⟨row, s, prior, acc, added, next, t, path, adv, rest⟩
    cases adv <;> simp_all

private theorem entry_selection (d : RowContext C P Ty) (x : RowAccess d.toRowRun)
    (before : ∀ name, rootSel x.before d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) :
    ∀ name, rootSel x.after d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  intro name
  simpa only [rootSel, entry_binding d x name] using before name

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

omit [DecidableEq Ty] in
private theorem returned_shape {s : Store} {act : ActId} {val : Valuation}
    {c : Ctx Ty} {refs : List (String × Option Sel)} {p : RPlace Ty} {v i : Nat} {sel : Sel}
    (formed : resolveFormation c val s act refs (p.extend [.payload v i]) = some sel) :
    SibsO (some sel) ∧ NodupO (some sel) := by
  unfold resolveFormation at formed
  rw [resolve_final_step _ _ _ _ _ _ _ (by intro neq; cases neq)] at formed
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
  have clean := event_not_rejected d.reached.1.1 d.nodeAtRow pre e _ (d.whole_split events)
  rw [← (d.capturePositions pre).2.2.1] at clean
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ := d.reached.1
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
      simp only [hty, formRef] at clean
      split at clean <;> first | contradiction | assumption
  case formEntries r m keys i =>
    simp only [Ev.formedPlace] at place
    split at place <;> try contradiction
    cases place
    have good : formationRejection d.context (d.captures pre).input m = none := by
      simp only [evStep] at clean
      split at clean <;> first | contradiction | assumption
    obtain ⟨parts, ranges, selectors⟩ := formation_checks good
    have injective : ∀ k ∈ (writtenSteps d.context (m.extend [.keys i])).2,
        k.selectsElems = true → k.injectiveIn d.context.tc = true := by
      rw [written_keys]
      intro k mem selects
      rcases List.mem_append.mp mem with old | new
      · exact selector_injective cells parts ranges selectors k old selects
      · rw [List.mem_singleton.mp new]
        rfl
    exact formation_shape cells held known injective selection
  case selectRef q v binders =>
    simp only [Ev.formedPlace] at place
    cases h : binders.find? (·.1 == name) with
    | none => simp [h] at place
    | some pair =>
      simp only [h, Option.map_some, Option.some.injEq] at place
      subst p
      exact returned_shape selection

omit [DecidableEq Ty] in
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

private theorem captures_shape (pre : List (Ev Ty)) (isPrefix : pre <+: d.node.evs) {n : Nat}
    (bound : (d.captures pre).accesses ≤ n) (earlier : Earlier d n) :
    ∀ b ∈ (d.captures pre).rev, ∀ s sel reads, b.formed = some (s, sel, reads) → SibsO (some sel) ∧ NodupO (some sel) := by
  induction pre using snoc_induction with
  | nil => simp [RowRun.captures, capturesThrough]
  | snoc pre e ih =>
    obtain ⟨post, events⟩ := isPrefix
    rw [List.append_assoc, List.singleton_append] at events
    have fold : d.captures (pre ++ [e]) =
        captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot (d.captures pre) e := by
      simp [RowRun.captures, capturesThrough, List.foldl_append]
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
      exact source_formation_shape events.symm ranges formed (lookup_shape old)
    · exact old b oldCapture s sel reads formed

theorem name_not_special {name : String} (written : machineName name = false) :
    isEntryName name = false := by
  have noDollar : name.startsWith "$" = false := (Bool.or_eq_false_iff.mp written).1
  have absent (cs : List Char) (h : name.toList = '$' :: cs) : False := by
    have yes : name.startsWith "$" = true := String.startsWith_string_iff.mpr ⟨cs, by simpa using h.symm⟩
    rw [yes] at noDollar
    cases noDollar
  apply Bool.eq_false_iff.mpr
  intro yes
  have pref := beq_iff_eq.mp yes
  cases h : name.toList with
  | nil => simp [h] at pref
  | cons ch cs =>
    rw [h] at pref
    have eq : ch = '$' := by simpa using (congrArg List.head? pref)
    exact absent cs (eq ▸ h)

private theorem source_record {x : RowAccess d.toRowRun} {pre post : List (Ev Ty)} {e : Ev Ty} {i : Nat}
    {name : String} {ts : List Place} {base : RefSupport}
    (events : d.node.evs = pre ++ e :: post) (binder : e.boundRefs[i]? = some name)
    (source : x.sourceAt pre e i name ts base) (earlier : Earlier d (RowEvent.accesses x.prior).length) :
    isEntryName name = false ∧
    ∀ sel, recordSel ts base.base = some sel → SibsO (some sel) ∧ NodupO (some sel) := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have eventMem : e ∈ d.node.evs := by simp [events]
  have written := ReleaseOwners.event_names names (List.mem_of_getElem? d.body) d.whole
    (List.mem_of_getElem? d.atWhole) e (d.mem_whole eventMem) name (by
      have mem := List.mem_of_getElem? binder
      cases e <;> simp_all [Ev.boundRefs, Ev.names])
  refine ⟨name_not_special written, ?_⟩
  obtain ⟨le, count, _, s, sel, reads, snap, formation, selection, _⟩ := source
  have atStart : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length := by omega
  intro q eq
  rw [selection] at eq
  cases eq
  have ranges := (Bool.and_eq_true_iff.mp (earlier _ atStart s snap).2).2
  have old := captures_shape pre ⟨e :: post, events.symm⟩ atStart earlier
  rw [← snap] at formation
  exact source_formation_shape events ranges formation (lookup_shape old)

/-- The arguments of a self-tail call are typed as the parameters are. -/
theorem tail_args_typed {d : RowRun C P Ty} {fn : Nat} {args : List (Arg Ty)}
    {writes : List (RPlace Ty)} {dest : List String}
    (mem : Ev.call fn args writes dest true ∈ d.node.evs) : argsTyped d.R.tc d.b d.b args 0 = true := by
  obtain ⟨_, _, _, typed, _⟩ := d.reached.1
  have check := (callsTyped_at typed d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole mem)).1
  simp only [evTyped] at check
  split at check
  · rename_i callee lookup
    have call := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1)
    have eq : fn = d.fn := by simpa using call.2
    subst fn
    rw [d.body] at lookup
    obtain rfl := Option.some.inj lookup
    exact call.1
  · contradiction

theorem first_tail {c : Ctx Ty} {a st : AState Ty} {es : List (Ev Ty)} {args : List (Arg Ty)}
    (first : tailCallArgs c a es = some (st, args)) :
    ∃ pre fn writes dest post, es = pre ++ .call fn args writes dest true :: post ∧
      st = pre.foldl (fun state e => (evStep c state e).1) a := by
  induction es generalizing a with
  | nil => cases first
  | cons e es ih =>
    have later (rest : tailCallArgs c (evStep c a e).1 es = some (st, args)) :
        ∃ pre fn writes dest post, e :: es = pre ++ .call fn args writes dest true :: post ∧
          st = pre.foldl (fun state e => (evStep c state e).1) a := by
      obtain ⟨pre, fn, writes, dest, post, events, state⟩ := ih rest
      exact ⟨e :: pre, fn, writes, dest, post, congrArg (List.cons e) events, state⟩
    cases e <;> try exact later first
    case call fn supplied writes dest tail =>
      cases tail
      · exact later first
      · have eq : (a, supplied) = (st, args) := Option.some.inj first
        cases eq
        exact ⟨[], fn, writes, dest, es, rfl, rfl⟩

private theorem shape_of_held {h : Held} {sel : Sel} {r : Root} (eq : h.sel? = some sel)
    (siblings : SibsO (some sel)) (distinct : NodupO (some sel)) : rangeHeldOk (r, h) = true := by
  cases h with
  | owned | ref => rfl
  | range base es ks =>
    have he : Sel.elems base es = sel := Option.some.inj eq
    subst sel
    exact range_ok siblings distinct

/-- A reference formed with no earlier binding of its node, in a store whose
ranges are well formed, is a well-formed range or no range. -/
theorem formed_range {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {val : Valuation} {s : Store} {act : ActId}
    {h : Held} {sel : Sel} (cells : LawfulCells c.tc) (held : rangesWellFormed s = true)
    (parts : namesPart p = false) (ranges : rangeRejection c a p = none) (selectors : selectorRejection c p = none)
    (formed : resolveFormation c val s act [] p = some sel) (eq : h.sel? = some sel) (r : Root) :
    rangeHeldOk (r, h) = true := by
  obtain ⟨siblings, distinct⟩ := formation_shape cells held
    (fun _ _ found => by simp [List.lookup] at found) (selector_injective cells parts ranges selectors) formed
  exact shape_of_held eq siblings distinct

private theorem selects_eq {h : Held} {sel : Sel} (ok : h.selects sel = true) : h.sel? = some sel := by
  cases h <;> cases sel <;> simp_all [Held.selects, Held.sel?]

private theorem record_eq {h : Held} {ts : List Place} (targets : h.targets = some ts) :
    ∃ sel, recordSel ts h.base = some sel ∧ h.sel? = some sel := by
  cases h with
  | owned => simp [Held.targets] at targets
  | ref p _ =>
    have eq : [p] = ts := Option.some.inj targets
    subst ts
    exact ⟨.one p, rfl, rfl⟩
  | range b es _ =>
    have eq : es = ts := Option.some.inj targets
    subst ts
    exact ⟨.elems b es, rfl, rfl⟩

omit [DecidableEq Ty] in
private theorem atomic_ref {e : List (Ev Ty)} {act : ActId} {r : Root} {h : Held} {ts : List Place}
    (check : atomicBindMatches act e r ts h.support = true) (targets : h.targets = some ts) :
    passedOutside act (r, h) = true ∧ rangeHeldOk (r, h) = true := by
  unfold atomicBindMatches at check
  split at check <;> try contradiction
  simp only [Bool.and_eq_true] at check
  obtain ⟨⟨_, base⟩, state⟩ := check
  have support : h.support = ⟨none, []⟩ := beq_iff_eq.mp base
  cases h with
  | owned => simp [Held.targets] at targets
  | range => simp [Held.support, Held.base] at support
  | ref q ks =>
    simp only [Held.targets, Option.some.injEq] at targets
    subst targets
    have noKeys : ks = [] := by simpa [Held.support, Held.base, Held.selectors] using support
    subst noKeys
    obtain ⟨qroot, path⟩ := q
    cases qroot <;> cases path <;> simp at state
    cases r <;> simp [passedOutside, outsideAct, rangeHeldOk, Held.targets, Held.support, Held.base,
      Held.selectors, RefSupport.places]

private theorem new_reference {x : RowAccess d.toRowRun} {h : Held} {ts : List Place}
    (record : .refBind x.access.place.root ts h.support ∈ x.added)
    (targets : h.targets = some ts) (source : d.sourceRecords) (earlier : Earlier d (RowEvent.accesses x.prior).length) :
    passedOutside d.f.act (x.access.place.root, h) = true ∧ rangeHeldOk (x.access.place.root, h) = true := by
  rcases source.2 x _ ts h.support record with atomic | ⟨pre, e, post, i, name, events, binder, root, form⟩
  · exact atomic_ref atomic targets
  · obtain ⟨special, shape⟩ := source_record events binder form earlier
    obtain ⟨sel, hs, selected⟩ := record_eq targets
    obtain ⟨siblings, distinct⟩ := shape sel hs
    exact ⟨by simp [root, passedOutside, special], shape_of_held selected siblings distinct⟩

private theorem advance_held {r : StrandReach} {row next : Row P} {s t : Store} {act : ActId}
    {access : Access} {records : List RowEvent}
    (advance : RowAdvance r row s access records next t) (old : heldWellFormed s act = true)
    (claimOwned : ∀ h, access.claim = true → .access access (some h) ∈ records → h.targets = none)
    (newRef : ∀ h ts, .refBind access.place.root ts h.support ∈ records → h.targets = some ts →
      passedOutside act (access.place.root, h) = true ∧ rangeHeldOk (access.place.root, h) = true) :
    heldWellFormed t act = true := by
  cases advance with
  | read => exact old
  | consume _ _ _ put => exact put_held put old (by simp)
  | @write _ value _ _ _ _ _ _ put =>
    apply put_held put old
    intro h whole written
    have same : value = h := Option.some.inj written
    subst h
    cases ht : value.targets with
    | none =>
      cases value <;> cases access.place.root <;>
        simp_all [Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places, passedOutside,
          rangeHeldOk]
    | some ts =>
      have bind : .refBind access.place.root ts value.support ∈ RowEvent.ofWrite access access.place value := by
        simp [RowEvent.ofWrite, whole, ht]
      exact newRef value ts bind ht
  | @claim _ _ _ _ _ _ value _ eq _ _ _ put =>
    cases value with
    | none => cases put; exact old
    | some h =>
      apply put_held put old
      intro value _ written
      have same : h = value := Option.some.inj written
      subst value
      have hv := claimOwned h (by rw [eq]) (by simp)
      cases h <;> cases access.place.root <;>
        simp_all [Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places, passedOutside,
          rangeHeldOk]

theorem claim_owned (x : RowAccess d.toRowRun) (h : Held) (claim : x.access.claim = true)
    (mem : .access x.access (some h) ∈ x.added) : h.targets = none := by
  obtain ⟨tail, final⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have checked := d.claims x.access (some h) (by simp [final, mem]) claim
  cases h <;> simp_all [Held.targets]

private theorem facts_at_cuts (d : RowContext C P Ty)
    (step : ∀ x : RowAccess d.toRowRun, Earlier d (RowEvent.accesses x.prior).length → Facts d x.after) :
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

/-- Each access keeps the facts it is made in, given those at every earlier cut. -/
private theorem step_facts (d : RowContext C P Ty) (source : d.sourceRecords)
    (y : RowAccess d.toRowRun) (earlier : Earlier d (RowEvent.accesses y.prior).length) : Facts d y.after := by
  have before := earlier _ (Nat.le_refl _) _ y.path.storeBefore
  exact ⟨entry_selection d y before.1, advance_held y.advance before.2 (claim_owned y)
    (fun _ _ mem targets => new_reference mem targets source earlier)⟩

theorem references (d : RowContext C P Ty) (source : d.sourceRecords)
    (x : RowAccess d.toRowRun) : Facts d x.before := by
  have count : (RowEvent.accesses x.prior).length ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨pre, e, sa, position⟩ := x.positions.1
    have lt := (List.getElem?_eq_some_iff.mp (x.static_at position)).1
    rw [d.access_count]
    exact Nat.le_of_lt lt
  exact facts_at_cuts d (step_facts d source) _ count _ x.path.storeBefore

/-- The cut after every access of the row is the store the row leaves: no
step of a row but its access changes the store. -/
theorem final_snapshot (d : RowContext C P Ty) :
    d.snapshot (RowEvent.accesses d.events).length = some d.store := by
  obtain ⟨_, path⟩ : ∃ row,
      RowPrefix d.st.reach d.start d.m.store row d.store d.events :=
    execRow_induction d.st.reach d.start d.m.store
      d.store d.events d.ctl d.result
      (fun s es => ∃ row, RowPrefix d.st.reach d.start d.m.store row s es)
      ⟨_, .entry⟩ (fun path step _ _ => ⟨_, .step path step⟩)
  exact path.storeBefore

/-- The references are well formed at every cut of the row. -/
theorem held_at_cut (d : RowContext C P Ty) (source : d.sourceRecords) {n : Nat} {s : Store}
    (bound : n ≤ (RowEvent.accesses d.events).length) (cut : d.snapshot n = some s) :
    heldWellFormed s d.f.act = true :=
  (facts_at_cuts d (step_facts d source) n bound s cut).2

/-- The facts hold in the store the row leaves. -/
theorem references_at_end (d : RowContext C P Ty) (source : d.sourceRecords) :
    Facts d d.store :=
  facts_at_cuts d (step_facts d source) _ (Nat.le_refl _) _ (final_snapshot d)

end

end RowPrefixReferencesProof

/-- The references before each access and at the row's end. -/
theorem rowPrefixReferences : RowPrefixReferences := by
  intro C P Ty _ _ d source
  exact ⟨fun x => RowPrefixReferencesProof.references d source x,
    RowPrefixReferencesProof.references_at_end d source⟩

end Kernel
