module

public import Whitefoot.OwnProofs.RowPrefixPositions
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.Resolution
public import Whitefoot.OwnProofs.ReachTypes
public import Whitefoot.OwnProofs.RowPrefixReferences

/-!
# One reference binding (part L4, block D, part 5c4d)

Every formation in an event reads the incoming snapshot. The writes of
the event install the captured references while leaving their storage
and the roots used to resolve their locations fixed.
-/

@[expose] public section


namespace Kernel

variable {kw : ReadWidths}
namespace RowBinding

variable {Ty : Type} [DecidableEq Ty]

private theorem distinct_binders {bs : List (String × Nat)} (hf : fieldBindersFormed bs = true) :
    (bs.map Prod.fst).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1

omit [DecidableEq Ty] in
private theorem bind_paths {a : AState Ty} {name : String} {ls : List (Loc Ty)}
    {subjects : RefSubjects Ty} {capturedRange : Bool} {deps : List (SelectionDep Ty)}
    {h : Holder Ty} (hm : h ∈ (a.bindRef name ls subjects capturedRange deps).holders) (hn : h.name = name) :
    h.targets = ls ∧ h.dependencies = deps := by
  simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
  rcases hm with ⟨_, other⟩ | rfl
  · simp [hn] at other
  · exact ⟨rfl, rfl⟩

omit [DecidableEq Ty] in
private theorem extend_append (l : Loc Ty) (xs ys : List (StepR Ty)) :
    (l.extend xs).extend ys = l.extend (xs ++ ys) := by
  cases l <;> simp [Loc.extend, RPlace.extend, List.append_assoc]

/-- A projection retains its source dependencies. A set selection also
pairs every possible target with the selecting path and its own
dependencies, in the same state as the source. -/
def KeepsSources (a : AState Ty) (p : RPlace Ty) (e : Ev Ty) (h : Holder Ty) : Prop :=
  (∀ d ∈ dependenciesOf a p, d ∈ h.dependencies) ∧
    match e with
    | .formEntries _ _ keys _ =>
      ∀ t ∈ h.targets, ∀ l, l ∈ resolve a keys ∨ (∃ d ∈ dependenciesOf a keys, d.selector = l) →
        SelectionDep.mk t l ∈ h.dependencies
    | _ => True

/-- The static output names exactly the locations of the written source
in the incoming state. The successful check also gives a valid source
holder when the written place starts through a reference variable. -/
private theorem formed_source {c : Ctx Ty} {a : AState Ty} {e : Ev Ty}
    {h : Holder Ty} {p : RPlace Ty} {prog : OwnProgram Ty} {fn : Nat}
    (typed : evTyped c.tc prog fn c.body e = true) (formed : e.referentFormed c = true)
    (clean : (evStep c a e).2 = []) (hm : h ∈ (evStep c a e).1.holders)
    (hn : h.name ∈ e.boundRefs) (hp : e.formedPlace c h.name = some p) :
    KeepsSources a p e h ∧ h.targets = resolve a p ∧ FirstEvent.Ready c a p ∧
      .deref ∉ (writtenSteps c p).2 := by
  have extended {q : RPlace Ty} {step : StepR Ty} (nd : step ≠ .deref)
      (hform : !(writtenSteps c q).2.contains .deref = true) :
      .deref ∉ (writtenSteps c (q.extend [step])).2 := by
    have base : .deref ∉ (writtenSteps c q).2 := by simpa using hform
    have hd : .deref ∉ ([step] : List (StepR Ty)) := by simpa using Ne.symm nd
    rw [writtenSteps, FirstEvent.holder_extend c q [step] hd]
    rcases q with ⟨root, steps⟩
    cases steps with
    | nil =>
      cases root <;> simpa [holderOf, RPlace.extend] using hd
    | cons first rest =>
      cases he : holderOf c ⟨root, first :: rest⟩ <;>
        simp only [writtenSteps, he] at base <;>
        simpa [RPlace.extend, List.cons_append, Ne.symm nd] using base
  cases e with
  | formRef name q =>
    have eq : h.name = name := by simpa [Ev.boundRefs] using hn
    have ep : q = p := by simpa [Ev.formedPlace, eq] using hp
    subst p
    simp only [evStep, formRef] at clean hm
    cases check : formationRejection c a q with
    | some _ => simp [check] at clean
    | none =>
      rw [check] at hm
      obtain ⟨targets, deps⟩ := bind_paths hm eq
      exact ⟨⟨fun d hd => deps.symm ▸ hd, trivial⟩, targets, FirstEvent.formation check,
        by simpa [Ev.referentFormed] using formed⟩
  | formRange name base lo hi =>
    have eq : h.name = name := by simpa [Ev.boundRefs] using hn
    cases ht : c.body.placeTy c.tc base with
    | none => simp [Ev.formedPlace, eq, ht] at hp
    | some t =>
      have ep : base.extend [.range t lo hi] = p := by simpa [Ev.formedPlace, eq, ht] using hp
      subst p
      simp only [evStep, formRange, ht, formRef] at clean hm
      cases check : formationRejection c a (base.extend [.range t lo hi]) with
      | some _ => simp [check] at clean
      | none =>
        rw [check] at hm
        obtain ⟨targets, deps⟩ := bind_paths hm eq
        exact ⟨⟨fun d hd => deps.symm ▸ hd, trivial⟩, targets, FirstEvent.formation check,
          extended (by simp) (by simpa [Ev.referentFormed] using formed)⟩
  | formEntries name m keys i =>
    have eq : h.name = name := by simpa [Ev.boundRefs] using hn
    have ep : m.extend [.keys i] = p := by simpa [Ev.formedPlace, eq] using hp
    subst p
    have mapFormed : !(writtenSteps c m).2.contains .deref = true := by
      simp only [Ev.referentFormed, Bool.and_eq_true] at formed
      exact formed.1
    simp only [evStep] at clean hm
    cases check : formationRejection c a m with
    | some _ =>
      cases checkKeys : formationRejection c a keys <;> simp [check, checkKeys] at clean
    | none =>
      cases checkKeys : formationRejection c a keys with
      | some _ => simp [check, checkKeys] at clean
      | none =>
        simp only [check, checkKeys, AState.bindEntries] at hm
        have ready := FirstEvent.formation check
        obtain ⟨targets, deps⟩ := bind_paths hm eq
        refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, extended (by simp) mapFormed⟩
        · intro d hd
          rw [deps]
          exact List.mem_eraseDups.mpr (List.mem_append.mpr (.inl hd))
        · intro t ht l hl
          rw [targets] at ht
          rw [deps]
          refine List.mem_eraseDups.mpr (List.mem_append.mpr (.inr
            (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨l, ?_, rfl⟩⟩)))
          rcases hl with hl | ⟨d, hd, rfl⟩
          · exact List.mem_append.mpr (.inl hl)
          · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d, hd, rfl⟩))
        · rw [targets]
          rcases m with ⟨root, steps⟩
          cases root with
          | binding x =>
            cases steps with
            | nil => rfl
            | cons first rest =>
              cases first <;> try rfl
              simp only [RPlace.extend, List.cons_append, resolve]
              cases a.holders.find? (·.name == x) with
              | none => rfl
              | some source =>
                rw [List.map_map]
                apply List.map_congr_left
                intro l _
                exact extend_append l rest [.keys i]
          | _ => rfl
        · intro x hx
          apply ready.1 x
          simpa only [FirstEvent.holder_extend _ _ _ (by simp : .deref ∉ ([.keys i] : List (StepR Ty)))] using hx
        · intro x hx
          apply ready.2 x
          simpa only [FirstEvent.owner_extend _ _ _ (by simp : .deref ∉ ([.keys i] : List (StepR Ty)))] using hx
  | selectRef q tag bs =>
    have unique : (bs.map Prod.fst).Nodup :=
      distinct_binders (Bool.and_eq_true_iff.mp typed).1
    simp only [evStep] at clean hm
    cases check : accessRejection c a q with
    | some _ => simp [check] at clean
    | none =>
      rw [check] at hm
      obtain ⟨i, pick, targets, deps⟩ := RowEdit.select_source a q tag bs unique h hm hn
      have ep : q.extend [.payload tag i] = p := by simpa [Ev.formedPlace, pick] using hp
      subst p
      have read := FirstEvent.access check
      refine ⟨⟨fun d hd => deps.symm ▸ hd, trivial⟩, ?_, ⟨?_, ?_⟩, extended (by simp)
        (by simpa [Ev.referentFormed] using formed)⟩
      · rw [targets]
        rcases q with ⟨root, steps⟩
        cases root with
        | binding x =>
          cases steps with
          | nil => rfl
          | cons first rest =>
            cases first <;> try rfl
            simp only [RPlace.extend, List.cons_append, resolve]
            cases a.holders.find? (·.name == x) with
            | none => rfl
            | some source =>
              rw [List.map_map]
              apply List.map_congr_left
              intro l _
              exact extend_append l rest [.payload tag i]
        | _ => rfl
      · intro x hx
        apply read.1 x
        simpa only [FirstEvent.holder_extend _ _ _ (by simp : .deref ∉ ([.payload tag i] : List (StepR Ty)))] using hx
      · intro x hx
        apply read.2 x
        simpa only [FirstEvent.owner_extend _ _ _ (by simp : .deref ∉ ([.payload tag i] : List (StepR Ty)))] using hx
  | _ => simp [Ev.boundRefs] at hn

/-- The concrete sets and handles a binder captures have witnesses in the new
holder whenever its operands did. A parameter may carry an additional set in
its entry binding. Selecting entries also brings in the set operand's
own place, even when the selection contains no entries. -/
def BindingSelectors : Prop :=
  ∀ (T : Type) [DecidableEq T] (c : Ctx T) (s : CaptureState T) (e : Ev T)
    (h : Holder T) (p : RPlace T) (prog : OwnProgram T) (fn : Nat) (val : Valuation)
    (entry now : Store) (act : ActId),
    evTyped c.tc prog fn c.body e = true → e.referentFormed c = true →
    (evStep c s.input e).2 = [] → h ∈ (evStep c s.input e).1.holders →
    h.name ∈ e.boundRefs → e.formedPlace c h.name = some p → h.targets ≠ [] →
    let prior := fun a => pathSelectors now act s.selectors a ++ crossedHandle c.tc c.body val now now act s.refs a
    let crossed := fun q (l : Loc T) => selectorCrossed c.tc val entry now act q l = true
    let fromPath := fun a => argSelectorsMatch c.tc val entry now act s.input a (prior a) = true
    let selects := fun q (l : Loc T) =>
      argLocHolds c.tc val (formationStore entry now act l.known.root) act l [q] none = true
    fromPath p →
    (match e with
    | .formEntries _ _ keys _ => fromPath keys ∧
        ∀ q, resolveFormation c val now act s.refs keys = some (.one q) →
          ∃ l ∈ resolve s.input keys, selects q l
    | _ => True) →
    ∀ q ∈ captureSelectors c val act s (some now) e h.name,
      (∃ t ∈ h.targets, inheritedSelector entry act q t.root = true ∨ crossed q t) ∨
      ∃ d ∈ h.dependencies, (inheritedSelector entry act q d.selector.root = true ∨ selects q d.selector) ∨
        crossed q d.selector

theorem bindingSelectors : BindingSelectors := by
  intro T dec c s e h p prog fn val entry now act typed formed clean member bound place nonempty
  intro prior crossed fromPath selects source other q hq
  obtain ⟨keep, targets, _⟩ := formed_source typed formed clean member bound place
  have inherited : q ∈ prior p →
      (∃ t ∈ h.targets, inheritedSelector entry act q t.root = true ∨ crossed q t) ∨
      ∃ d ∈ h.dependencies, (inheritedSelector entry act q d.selector.root = true ∨ selects q d.selector) ∨
        crossed q d.selector := by
    intro hq'
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp source q hq') with first | rest
    · obtain ⟨t, ht, yes⟩ := List.any_eq_true.mp first
      exact .inl ⟨t, targets.symm ▸ ht, Bool.or_eq_true_iff.mp yes⟩
    · obtain ⟨d, hd, yes⟩ := List.any_eq_true.mp rest
      exact .inr ⟨d, keep.1 d hd, (Bool.or_eq_true_iff.mp yes).imp_left Bool.or_eq_true_iff.mp⟩
  simp only [captureSelectors, place] at hq
  cases e <;> try exact inherited hq
  case formEntries r m keys i =>
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨fromKeys, selected⟩ := other
    cases hk : resolveFormation c val now act s.refs keys with
    | none => simp [hk] at hq
    | some sel =>
      cases sel with
      | elems => simp [hk] at hq
      | one set =>
        change q ∈ (match resolveFormation c val now act s.refs keys with
          | some (.one k) => prior p ++ prior keys ++ [k]
          | _ => []) at hq
        rw [hk] at hq
        rcases List.mem_append.mp hq with old | fresh
        · rcases List.mem_append.mp old with mapSource | keySource
          · exact inherited mapSource
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp fromKeys q keySource) with first | rest
          · obtain ⟨l, hl, yes⟩ := List.any_eq_true.mp first
            exact .inr ⟨⟨t, l⟩, keep.2 t ht l (.inl hl), (Bool.or_eq_true_iff.mp yes).imp_left .inl⟩
          · obtain ⟨d, hd, yes⟩ := List.any_eq_true.mp rest
            exact .inr ⟨⟨t, d.selector⟩, keep.2 t ht _ (.inr ⟨d, hd, rfl⟩),
              (Bool.or_eq_true_iff.mp yes).imp_left Bool.or_eq_true_iff.mp⟩
        · obtain rfl := List.mem_singleton.mp fresh
          obtain ⟨l, hl, yes⟩ := selected _ hk
          exact .inr ⟨⟨t, l⟩, keep.2 t ht l (.inl hl), .inl (.inr yes)⟩

private theorem capture_targets (sel : Sel) (ks : List Place) : (sel.capture ks).targets = some sel.places := by
  cases sel <;> rfl

private theorem capture_base (sel : Sel) (ks : List Place) : (sel.capture ks).base = sel.base? := by
  cases sel <;> rfl

/-- A reference is its selection with the key sets it depends on. -/
theorem record_held {held : Held} {ts : List Place} {sel : Sel}
    (targets : held.targets = some ts) (record : recordSel ts held.base = some sel) :
    held = sel.capture held.selectors := by
  cases held <;> simp [Held.targets] at targets
  all_goals subst ts
  all_goals simp [recordSel, Held.base] at record
  all_goals subst sel
  all_goals rfl

theorem recorded_write {P : Type} {reach : StrandReach} {row next : Row P}
    {s u : Store} {a : Access} {added : List RowEvent} {root : Root} {sel : Sel}
    (step : RowAdvance reach row s a added next u)
    {ts : List Place} {support : RefSupport} (record : .refBind root ts support ∈ added)
    (pick : recordSel ts support.base = some sel) :
    u = s.setRoot root (some (sel.capture support.selectors)) := by
  cases step with
  | read | consume | claim => simp at record
  | @write p value next s a u access defined put =>
    rcases hp : a.place with ⟨r, steps⟩
    cases steps with
    | cons i rest => simp [RowEvent.ofWrite, hp] at record
    | nil =>
      cases ht : value.targets with
      | none => simp [RowEvent.ofWrite, hp, ht] at record
      | some targets =>
        have eq : root = r ∧ ts = targets ∧ support = value.support := by
          simpa [RowEvent.ofWrite, hp, ht] using record
        obtain ⟨rfl, rfl, rfl⟩ := eq
        rw [hp, Store.put_root] at put
        exact (Option.some.inj put).symm.trans (congrArg (fun v => s.setRoot root (some v)) (record_held ht pick))

/-- Proofs about the store across an interval can follow the actual access
at each index. The first and last observations may be at event boundaries. -/
theorem root_interval {C P : Type} [Code C P] (d : RowInput C P Ty)
    {start count : Nat} {s : Store} {root : Root}
    (begin : d.snapshot start = some s) (within : start + count ≤ (RowEvent.accesses d.events).length)
    (kept : ∀ x : RowAccess d.toRowRun, start ≤ (RowEvent.accesses x.prior).length →
      (RowEvent.accesses x.prior).length < start + count → x.after.root? root = x.before.root? root) :
    (d.snapshot (start + count)).map (·.root? root) = some (s.root? root) := by
  induction count with
  | zero => simp [begin]
  | succ n ih =>
    obtain ⟨x, index⟩ := d.access_at (start + n) (by omega)
    have before : d.snapshot (start + n) = some x.before := by
      rw [← index]
      exact x.path.storeBefore
    have after := x.snapshot_after
    rw [index] at after
    rw [Nat.add_succ, after, Option.map_some, kept x (by omega) (by omega)]
    simpa only [before, Option.map_some] using ih (by omega) (fun y lo hi => kept y lo (by omega))

omit [DecidableEq Ty] in
theorem resolution_reads (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    {access : SAccess Ty} (h : access ∈ resolveAccesses kw c a p) : access.kind = .read :=
  resolveAccesses_read h

def binderWrite (name : String) : SAccess Ty := ⟨.write, [bindingLoc name], false, none, none⟩

/-- The binder writes come last in the event's accesses, after reads only.
A selection of entries also reads its key set [PRE-1]. -/
private theorem binder_accesses {c : Ctx Ty} {a : AState Ty} {k : Nat} {e : Ev Ty}
    {prog : OwnProgram Ty} {fn : Nat} (typed : evTyped c.tc prog fn c.body e = true)
    {name : String} (member : name ∈ e.boundRefs) :
    ∃ reads : List (SAccess Ty), evAccesses kw c a k e = reads ++ e.boundRefs.map binderWrite ∧
      (∀ x ∈ reads, x.kind = .read) ∧ e.boundRefs.Nodup := by
  cases e with
  | formRef name p => exact ⟨_, rfl, fun _ h => resolution_reads c a p h, by simp [Ev.boundRefs]⟩
  | formRange name base lo hi =>
    cases ht : c.body.placeTy c.tc base with
    | none => simp [evTyped, ht] at typed
    | some t => exact ⟨resolveAccesses kw c a (base.extend [.range t lo hi]),
        by simp [evAccesses, ht, Ev.boundRefs, binderWrite], fun _ h => resolution_reads _ _ _ h,
        by simp [Ev.boundRefs]⟩
  | selectRef p _ bs =>
    exact ⟨resolveAccesses kw c a p, by simp [evAccesses, Ev.boundRefs, binderWrite, List.map_map, Function.comp_def],
      fun _ h => resolution_reads _ _ _ h, distinct_binders (Bool.and_eq_true_iff.mp typed).1⟩
  | formEntries name m keys i =>
    refine ⟨resolveAccesses kw c a m ++ resolveAccesses kw c a keys ++ [⟨.read, resolve a keys, false, some keys, none⟩],
      by simp [evAccesses, Ev.boundRefs, binderWrite], ?_, by simp [Ev.boundRefs]⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact resolution_reads _ _ _ hx
    · exact resolution_reads _ _ _ hx
    · rfl
  | _ => simp [Ev.boundRefs] at member

private theorem unique_index {xs : List String} (unique : xs.Nodup) {i j : Nat} {name : String}
    (hi : xs[i]? = some name) (hj : xs[j]? = some name) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp unique
    cases i <;> cases j
    · rfl
    · simp at hi
      exact (absent (hi.symm ▸ List.mem_of_getElem? hj)).elim
    · simp at hj
      exact (absent (hj.symm ▸ List.mem_of_getElem? hi)).elim
    · exact congrArg Nat.succ (ih rest hi hj)

section Event

variable {C P : Type} [Code C P] {d : RowInput C P Ty}

private theorem same_access_stores (x y : RowAccess d.toRowRun)
    (index : (RowEvent.accesses x.prior).length = (RowEvent.accesses y.prior).length) :
    x.before = y.before ∧ x.after = y.after := by
  have before := x.path.storeBefore (point := d.f.point)
  rw [index] at before
  have after := x.snapshot_after
  rw [index] at after
  exact ⟨Option.some.inj (before.symm.trans (y.path.storeBefore (point := d.f.point))),
    Option.some.inj (after.symm.trans y.snapshot_after)⟩

/-- An event's operand reads and whole-reference writes determine the
root lookups at the next boundary, independently of the choice of holder. -/
theorem binding_lookups {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store}
    {prior later : List RowEvent} {name : String}
    (events : d.node.evs = pre ++ e :: post) (member : name ∈ e.boundRefs)
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (records : d.sourceRecords) :
    (∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → u.root? r = s.root? r) ∧
    (∀ n ∈ e.boundRefs, ∃ sel reads,
      captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e n = some (s, sel, reads) ∧
      u.root? (.binding d.f.act n) =
        some (sel.capture (captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e n))) ∧
    (∀ (k : Nat) (v : Store), (d.captures pre).accesses ≤ k → k ≤ (d.captures (pre ++ [e])).accesses →
      d.snapshot k = some v → ∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → v.root? r = s.root? r) := by
  let a := d.captures pre
  let stop := (d.captures (pre ++ [e])).accesses
  let start := a.accesses
  have he : e ∈ d.node.evs := by simp [events]
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  obtain ⟨reads, batch, allRead, unique⟩ :=
    binder_accesses (kw := d.widths) (c := d.context) (a := a.input) (k := a.index) typed member
  have endIndex : stop = start + reads.length + e.boundRefs.length := by
    have h : d.captures (pre ++ [e]) = captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot a e := by
      simp [RowRun.captures, capturesThrough, a, List.foldl_append]
    simp only [stop, h, captureEvent, batch, List.length_append, List.length_map, start]
    omega
  have startStore : d.snapshot start = some s := (d.position_of_boundary pre s prior before).2.2.2.1
  have stopStore : d.snapshot stop = some u :=
    (d.position_of_boundary (pre ++ [e]) u later after).2.2.2.1
  have limit : stop ≤ (RowEvent.accesses d.events).length := by
    have hx := (d.capturePositions (pre ++ [e])).2.1
    have splitEvents : d.node.evs = (pre ++ [e]) ++ post := by simpa [List.append_assoc] using events
    rw [d.access_count, splitEvents, (d.capturePositions (pre ++ [e])).2.2.2 post,
      List.length_append, ← hx]
    exact Nat.le_add_right _ _
  have emit {i : Nat} {n : String} (hn : e.boundRefs[i]? = some n) :
      ∃ (w : RowAccess d.toRowRun) (sel : Sel) (pageReads : List (Nat × Place)),
        (RowEvent.accesses w.prior).length = start + reads.length + i ∧
        captureSelection d.context (d.R.val d.m d.f) d.f.act a (some s) e n = some (s, sel, pageReads) ∧
        w.after = w.before.setRoot (.binding d.f.act n)
          (some (sel.capture (captureSelectors d.context (d.R.val d.m d.f) d.f.act a (some s) e n))) := by
    obtain ⟨w, ts, support, _, index, record, captured, sel, pageReads, snap, capture, pick, keys⟩ :=
      records.1 pre e post events i n hn
    have eq : captured = s := Option.some.inj (snap.symm.trans startStore)
    subst captured
    refine ⟨w, sel, pageReads, by dsimp only [start, stop, a] at endIndex index ⊢; omega, capture, ?_⟩
    have written := recorded_write w.advance record pick
    rw [keys] at written
    exact written
  have effect (x : RowAccess d.toRowRun) (lo : start ≤ (RowEvent.accesses x.prior).length)
      (hi : (RowEvent.accesses x.prior).length < stop) :
      x.after = x.before ∨ ∃ (i : Nat) (n : String) (held : Held), e.boundRefs[i]? = some n ∧
        (RowEvent.accesses x.prior).length = start + reads.length + i ∧
        x.after = x.before.setRoot (.binding d.f.act n) (some held) := by
    let ix := (RowEvent.accesses x.prior).length
    obtain ⟨otherPre, otherEvent, sa, atEvent⟩ := x.positions.1
    have atGlobal := RowAccess.static_at atEvent
    have pos : (nodeAccesses d.widths d.context d.input pre).length = start := (d.capturePositions pre).2.1.symm
    have global : nodeAccesses d.widths d.context d.input d.node.evs =
        (nodeAccesses d.widths d.context d.input pre ++ (reads ++ e.boundRefs.map binderWrite)) ++
        nodeAccessesFrom d.widths d.context (a.index + 1) (evStep d.context a.input e).1 post := by
      simp only [events, (d.capturePositions pre).2.2.2 _, nodeAccessesFrom, batch, List.append_assoc, a]
    have inBatch : ix < (nodeAccesses d.widths d.context d.input pre ++ (reads ++ e.boundRefs.map binderWrite)).length := by
      simp only [List.length_append, List.length_map, pos]
      change ix < stop at hi
      omega
    have atBatch : (reads ++ e.boundRefs.map binderWrite)[ix - start]? = some sa := by
      rw [global, List.getElem?_append_left inBatch, List.getElem?_append_right (pos.symm ▸ lo), pos] at atGlobal
      exact atGlobal
    by_cases first : ix - start < reads.length
    · rw [List.getElem?_append_left first] at atBatch
      have kind := allRead _ (List.mem_of_getElem? atBatch)
      have matchKind := (x.positions.2 _ _ _ atEvent).2.1
      simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matchKind
      exact .inl (x.advance.read_store (matchKind.1.1.1.trans kind))
    · rw [List.getElem?_append_right (Nat.le_of_not_gt first), List.getElem?_map] at atBatch
      obtain ⟨n, nn, _⟩ := Option.map_eq_some_iff.mp atBatch
      obtain ⟨w, sel, _, index, _, write⟩ := emit nn
      have current : ix = start + reads.length + (ix - start - reads.length) := by omega
      obtain ⟨beforeEq, afterEq⟩ := same_access_stores x w (current.trans index.symm)
      exact .inr ⟨_, n, sel.capture (captureSelectors d.context (d.R.val d.m d.f) d.f.act a (some s) e n),
        nn, current, by rw [beforeEq, afterEq, write]⟩
  have third : ∀ (k : Nat) (v : Store), start ≤ k → k ≤ stop → d.snapshot k = some v →
      ∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → v.root? r = s.root? r := by
    intro k v lo hi snap r unaffected
    have result := root_interval d (root := r) (count := k - start) startStore (by omega) (by
      intro x lo' hi'
      rcases effect x lo' (by omega) with read | ⟨i, n, sel, hn, index, write⟩
      · rw [read]
      · rw [write, Store.root?_setRoot_other _ _ (unaffected n (List.mem_of_getElem? hn))])
    rwa [show start + (k - start) = k by omega, snap, Option.map_some, Option.some.injEq] at result
  refine ⟨?_, ?_, fun k v lo hi snap => third k v lo hi snap⟩
  · intro r unaffected
    have result := root_interval d (root := r) (count := stop - start) startStore (by omega) (by
      intro x lo hi
      rcases effect x lo (by omega) with read | ⟨i, n, held, hn, index, write⟩
      · rw [read]
      · rw [write, Store.root?_setRoot_other _ _ (unaffected n (List.mem_of_getElem? hn))])
    rwa [show start + (stop - start) = stop by omega, stopStore, Option.map_some, Option.some.injEq] at result
  · intro n hn
    obtain ⟨i, atName⟩ := List.mem_iff_getElem?.mp hn
    obtain ⟨w, sel, pageReads, index, capture, write⟩ := emit atName
    have next := w.snapshot_after
    rw [index] at next
    let cut := start + reads.length + i + 1
    have bound : cut ≤ stop := by have := (List.getElem?_eq_some_iff.mp atName).1; omega
    have result := root_interval d (root := .binding d.f.act n) (count := stop - cut) next (by omega) (by
      intro x lo hi
      rcases effect x (by omega) (by omega) with read | ⟨j, y, other, hy, index', write'⟩
      · rw [read]
      · rw [write', Store.root?_setRoot_other]
        intro eq
        have same : n = y := by simpa using eq
        subst y
        have := unique_index unique atName hy
        omega)
    have output : u.root? (.binding d.f.act n) =
        some (sel.capture (captureSelectors d.context (d.R.val d.m d.f) d.f.act a (some s) e n)) := by
      rw [show cut + (stop - cut) = stop by omega, stopStore, Option.map_some, Option.some.injEq,
        write, Store.root?_setRoot_self] at result
      exact result
    exact ⟨sel, pageReads, capture, output⟩

end Event

section TypedWalk

variable {tc : TypeCells Ty} {val : Valuation} {s u : Store} {rt : Root → Option Ty}

omit [DecidableEq Ty] in
theorem declared_get (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    {q : Place} (typed : (rt q.root).isSome = true) : u.get? q = s.get? q := by
  simp only [Store.get?, same q.root typed]

omit [DecidableEq Ty] in
theorem address_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (q : Place) : RowEdit.addressTy tc u rt q = RowEdit.addressTy tc s rt q := by
  unfold RowEdit.addressTy
  cases h : rt q.root with
  | none => rfl
  | some t =>
    simp only [Option.bind_some]
    exact RowEdit.route_eq ⟨q.root, []⟩ t q.path (fun p hp => declared_get same (by simp [hp, h]))

omit [DecidableEq Ty] in
theorem storage_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (q : Place) : RowEdit.storageAt tc u rt q = RowEdit.storageAt tc s rt q := by
  simp only [RowEdit.storageAt, address_eq same q]

private theorem slot_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (z : Sel) (step : StepR Ty) : RowEdit.slotBase tc u rt z step = RowEdit.slotBase tc s rt z step := by
  cases step <;> cases z <;> simp [RowEdit.slotBase, StepR.baseTy?, storage_eq same, address_eq same]

theorem selection_type_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (z : Sel) (want : Ty) : RowEdit.selectionTyped tc u rt want z = RowEdit.selectionTyped tc s rt want z := by
  cases z <;> simp [RowEdit.selectionTyped, address_eq same, storage_eq same]

theorem placed_type_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (z : Sel) (want : Ty) : RowEdit.selectionPlaced tc u rt want z = RowEdit.selectionPlaced tc s rt want z :=
  selectionPlaced_congr (fun z => selection_type_eq same z want)
    fun _ _ => wordPos_congr fun z _ => address_eq same z

private theorem slot_declared {step : StepR Ty} {q : Place} {t : Ty} (kind : step.baseTy? = some t)
    (typed : RowEdit.slotBase tc s rt (.one q) step = true) : (rt q.root).isSome = true := by
  cases h : rt q.root with
  | some _ => rfl
  | none =>
    cases step <;> simp [StepR.baseTy?] at kind <;>
      simp [RowEdit.slotBase, StepR.baseTy?, RowEdit.storageAt, RowEdit.addressTy, h] at typed

/-- At a typed slot step, its descriptor and segment data belong to a
declared root. Other resolved projections need no store lookup. -/
private theorem step_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    {z : Sel} {step : StepR Ty} (nd : step ≠ .deref)
    (typed : RowEdit.slotBase tc s rt z step = true) :
    selStep tc val u z step = selStep tc val s z step ∧
    z.stepBound tc val u step = z.stepBound tc val s step ∧
    z.stepShaped tc val u step = z.stepShaped tc val s step := by
  cases z with
  | elems b es => cases step <;> exact ⟨rfl, rfl, rfl⟩
  | one q =>
    have observe (h : step.baseTy?.isSome = true) :
        u.get? q = s.get? q ∧ descriptor u q = descriptor s q ∧
        wordAt u q Layout.len = wordAt s q Layout.len := by
      obtain ⟨t, eq⟩ := Option.isSome_iff_exists.mp h
      have decl := slot_declared eq typed
      have words (i : Nat) : wordAt u q i = wordAt s q i := by
        rw [wordAt, wordAt, declared_get same (q := q.below [i]) decl]
      exact ⟨declared_get same decl, by simp only [descriptor, words], words _⟩
    -- A keyed step reads the map itself at a declared root.
    have keyed (typedKey : (RowEdit.storageAt tc s rt q).any tc.keyed = true) : u.get? q = s.get? q := by
      cases h : rt q.root with
      | some _ => exact declared_get same (by simp [h])
      | none => simp [RowEdit.storageAt, RowEdit.addressTy, h] at typedKey
    cases step <;> try exact ⟨rfl, rfl, rfl⟩
    all_goals try exact (nd rfl).elim
    case key i =>
      have get := keyed typed
      simp only [selStep, Sel.stepBound, Sel.stepShaped, get, and_self]
    case keys i =>
      have get := keyed typed
      simp only [selStep, Sel.stepBound, Sel.stepShaped, get, and_self]
    case content =>
      -- a content step reads a handle at a declared root
      have get : u.get? q = s.get? q := by
        cases h : rt q.root with
        | some _ => exact declared_get same (by simp [h])
        | none => simp [RowEdit.slotBase, RowEdit.addressTy, h] at typed
      simp only [selStep, Sel.stepBound, Sel.stepShaped, get, and_self]
    all_goals
      obtain ⟨get, desc, len⟩ := observe rfl
      simp only [selStep, Sel.stepBound, Sel.stepShaped, Sel.len?, Sel.lenShaped, Sel.pageBound, get, desc,
        len, and_self]

/-- The first projection is the check for raw concretization, the second
for a formation walk. Both use the same typed slot bases. -/
theorem walk_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (steps : List (StepR Ty)) (z : Option Sel) (nd : .deref ∉ steps)
    (typed : basesTyped tc val s rt z steps = true) :
    steps.foldl (fun o a => o.bind fun x => selStep tc val u x a) z =
      steps.foldl (fun o a => o.bind fun x => selStep tc val s x a) z ∧
    basesTyped tc val u rt z steps = true ∧
    steps.foldl (fun o a => o.bind fun x => formationStep tc val u x a) z =
      steps.foldl (fun o a => o.bind fun x => formationStep tc val s x a) z := by
  induction steps generalizing z with
  | nil => simp [basesTyped]
  | cons a steps ih =>
    cases z with
    | none => simp [basesTyped] at typed
    | some z =>
      have hd : a ≠ .deref := fun eq => nd (eq ▸ List.mem_cons_self)
      have tail : .deref ∉ steps := fun h => nd (List.mem_cons_of_mem _ h)
      obtain ⟨slot, rest⟩ := Bool.and_eq_true_iff.mp typed
      obtain ⟨step, bound, shape⟩ := step_eq (val := val) same hd slot
      obtain ⟨raw, bases, formed⟩ := ih (selStep tc val s z a) tail rest
      refine ⟨?_, ?_, ?_⟩
      · simpa only [List.foldl_cons, Option.bind_some, step] using raw
      · simpa only [basesTyped, slot_eq same, step, slot, Bool.true_and] using bases
      · simp only [List.foldl_cons, Option.bind_some, formationStep, step, bound, shape]
        split
        · exact formed
        · exact (ov_formation_none tc val u steps).trans (ov_formation_none tc val s steps).symm

private theorem typed_step_at (steps : List (StepR Ty)) (start : Option Sel)
    (typed : basesTyped tc val s rt start steps = true) {i : Nat} {step : StepR Ty}
    (atStep : steps[i]? = some step) : ∃ z,
    (steps.take i).foldl (fun o a => o.bind fun x => selStep tc val s x a) start = some z ∧
      RowEdit.slotBase tc s rt z step = true := by
  induction steps generalizing start i with
  | nil => simp at atStep
  | cons a steps ih =>
    cases start with
    | none => simp [basesTyped] at typed
    | some z =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp typed
      cases i with
      | zero =>
        have eq : a = step := by simpa using atStep
        subst step
        exact ⟨z, rfl, head⟩
      | succ i =>
        simpa only [List.take_succ_cons, List.foldl_cons, Option.bind_some] using
          ih (selStep tc val s z a) tail (i := i) atStep

omit [DecidableEq Ty] in
/-- The offset query on a selected base is the bound `Sel.stepBound` checks. -/
private theorem holds_ltLen {act : ActId} {q : RPlace Ty} {z : Sel} (i : Sym)
    (selected : concretize tc val s act q = some z) :
    (Query.ltLen i q).holds tc val s act = (z.len? s).any fun n => decide (val i < n) := by
  have len : lenOf tc val s act q = z.len? s := by cases z <;> simp [lenOf, selected, Sel.len?]
  simp only [Query.holds, len]
  cases z.len? s <;> rfl

omit [DecidableEq Ty] in
private theorem holds_leLen {act : ActId} {q : RPlace Ty} {z : Sel} (i : Sym)
    (selected : concretize tc val s act q = some z) :
    (Query.leLen i q).holds tc val s act = (z.len? s).any fun n => decide (val i ≤ n) := by
  have len : lenOf tc val s act q = z.len? s := by cases z <;> simp [lenOf, selected, Sel.len?]
  simp only [Query.holds, len]
  cases z.len? s <;> rfl

omit [DecidableEq Ty] in
/-- The bounds of a path hold in another store where, at each of its steps,
either a path that begins alike has them there, or the walk before the step
and the bound of the step are the same in both. -/
theorem bounds_moved {act : ActId} {p : RPlace Ty}
    (each : ∀ i step, p.steps[i]? = some step →
      (∃ p' : RPlace Ty, boundedIn (fun q => q.holds tc val u act) p' = true ∧ shapedAlong tc val u act p' = true ∧
        p'.steps[i]? = some step ∧ p'.take i = p.take i) ∨
      (concretize tc val u act (p.take i) = concretize tc val s act (p.take i) ∧
        ∀ z, concretize tc val s act (p.take i) = some z →
          z.stepBound tc val u step = z.stepBound tc val s step ∧
          z.stepShaped tc val u step = z.stepShaped tc val s step))
    (bounds : boundedIn (fun q => q.holds tc val s act) p = true) (shape : shapedAlong tc val s act p = true) :
    boundedIn (fun q => q.holds tc val u act) p = true ∧ shapedAlong tc val u act p = true := by
  constructor
  · simp only [boundedIn, List.all_eq_true] at bounds ⊢
    intro i hi
    have old := bounds i hi
    cases atStep : p.steps[i]? with
    | none => rfl
    | some step =>
      rcases each i step atStep with ⟨p', there, _, here, prefixes⟩ | ⟨prefixEq, stepEq⟩
      · have at' := List.all_eq_true.mp there i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp here).1)
        rw [here, prefixes] at at'
        exact at'
      rw [atStep] at old
      cases before : concretize tc val s act (p.take i) with
      | none =>
        cases step <;> first | rfl | (exfalso; revert old; simp [Query.holds, lenOf, before])
      | some z =>
        have bound := (stepEq z before).1
        have after := prefixEq.trans before
        cases step with
        | index t j =>
          have hu := holds_ltLen (val := val) (s := u) (act := act) j after
          have hs := holds_ltLen (val := val) (s := s) (act := act) j before
          change (Query.ltLen j (p.take i)).holds tc val s act = true at old
          change (Query.ltLen j (p.take i)).holds tc val u act = true
          have eq : (z.len? u).any (fun n => decide (val j < n)) = (z.len? s).any (fun n => decide (val j < n)) := bound
          rw [hu, eq, ← hs]
          exact old
        | segment t j =>
          have hu := holds_ltLen (val := val) (s := u) (act := act) j after
          have hs := holds_ltLen (val := val) (s := s) (act := act) j before
          change (Query.ltLen j (p.take i)).holds tc val s act = true at old
          change (Query.ltLen j (p.take i)).holds tc val u act = true
          have eq : (z.len? u).any (fun n => decide (val j < n)) = (z.len? s).any (fun n => decide (val j < n)) := bound
          rw [hu, eq, ← hs]
          exact old
        | range t lo hi =>
          have hu := holds_leLen (val := val) (s := u) (act := act) hi after
          have hs := holds_leLen (val := val) (s := s) (act := act) hi before
          change (Query.leLen hi (p.take i)).holds tc val s act = true at old
          change (Query.leLen hi (p.take i)).holds tc val u act = true
          have eq : (z.len? u).any (fun n => decide (val hi ≤ n)) = (z.len? s).any (fun n => decide (val hi ≤ n)) := bound
          rw [hu, eq, ← hs]
          exact old
        | page t j =>
          have hu : (Query.ltPageCount t j (p.take i)).holds tc val u act = Sel.pageBound tc u t (val j) z := by
            simp only [Query.holds, after, Option.any_some]
          have hs : (Query.ltPageCount t j (p.take i)).holds tc val s act = Sel.pageBound tc s t (val j) z := by
            simp only [Query.holds, before, Option.any_some]
          have eq : Sel.pageBound tc u t (val j) z = Sel.pageBound tc s t (val j) z := bound
          change (Query.ltPageCount t j (p.take i)).holds tc val s act = true at old
          change (Query.ltPageCount t j (p.take i)).holds tc val u act = true
          rw [hu, eq, ← hs]
          exact old
        | _ => rfl
  · simp only [shapedAlong, List.all_eq_true] at shape ⊢
    intro i hi
    have old := shape i hi
    cases atStep : p.steps[i]? with
    | none => rfl
    | some step =>
      rcases each i step atStep with ⟨p', _, there, here, prefixes⟩ | ⟨prefixEq, stepEq⟩
      · have at' := List.all_eq_true.mp there i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp here).1)
        rw [here, prefixes] at at'
        exact at'
      rw [atStep] at old
      cases before : concretize tc val s act (p.take i) with
      | none => simp only [prefixEq, before, Option.all_none]
      | some z =>
        simpa only [prefixEq, before, Option.all_some, (stepEq z before).2] using old

theorem known_eq (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    {act : ActId} {l : Loc Ty} {places : List Place} {base : Option RunBase}
    (root : rootSel u act l.known.root = rootSel s act l.known.root)
    (nd : .deref ∉ l.known.steps) (out : ∀ q, q ∈ places ∨ base.map RunBase.toPlace = some q → q.root.isFrozen = false)
    (typed : l.knownTyped tc val s rt act = true) (holds : locHolds tc val s act l places base = true) :
    l.knownTyped tc val u rt act = true ∧ locHolds tc val u act l places base = true := by
  let p := l.known
  let start := rootSel s act p.root
  have typed' : basesTyped tc val s rt start p.steps = true := typed
  obtain ⟨raw, typedAfter, _⟩ := walk_eq same p.steps start nd typed'
  have conc : concretize tc val u act p = concretize tc val s act p := by
    unfold concretize
    rw [root]
    exact raw
  have prefixEq (i : Nat) : concretize tc val u act (p.take i) = concretize tc val s act (p.take i) := by
    have hp : basesTyped tc val s rt start (p.steps.take i) = true :=
      TargetIdentities.bases_prefix (p.steps.drop i) _ (by rwa [List.take_append_drop])
    have no : .deref ∉ p.steps.take i := fun h => nd (List.mem_of_mem_take h)
    unfold concretize
    change (p.steps.take i).foldl _ (rootSel u act p.root) = (p.steps.take i).foldl _ start
    rw [root]
    exact (walk_eq same _ start no hp).1
  have stepInfo {i : Nat} {step : StepR Ty} (atStep : p.steps[i]? = some step) : ∃ z,
      concretize tc val s act (p.take i) = some z ∧
      z.stepBound tc val u step = z.stepBound tc val s step ∧
      z.stepShaped tc val u step = z.stepShaped tc val s step := by
    obtain ⟨z, before, slot⟩ := typed_step_at p.steps start typed' atStep
    exact ⟨z, before, (step_eq same (fun eq => nd (eq ▸ List.mem_of_getElem? atStep)) slot).2⟩
  have ⟨selection, known⟩ := Bool.and_eq_true_iff.mp holds
  have ⟨bounds, shape⟩ := Bool.and_eq_true_iff.mp known
  change boundedIn (fun q => q.holds tc val s act) p = true at bounds
  change shapedAlong tc val s act p = true at shape
  obtain ⟨bounds', shape'⟩ := bounds_moved (u := u) (fun i step atStep => .inr ⟨prefixEq i, fun z before => by
    obtain ⟨y, there, eq⟩ := stepInfo atStep
    obtain rfl : y = z := Option.some.inj (there.symm.trans before)
    exact eq⟩) bounds shape
  have selection' : locSelects tc val u act l places base = true :=
    Joins.selects_moved_outside conc out selection
  exact ⟨by unfold Loc.knownTyped; rw [root]; exact typedAfter,
    Bool.and_eq_true_iff.mpr ⟨selection', Bool.and_eq_true_iff.mpr ⟨bounds', shape'⟩⟩⟩

private theorem slot_of_parent (z : Sel) (a : StepR Ty)
    (parent : RowEdit.parentFits tc s rt z a = true) : RowEdit.slotBase tc s rt z a = true := by
  cases z with
  | one q =>
    cases a with
    | content => exact (Bool.and_eq_true_iff.mp parent).1
    | _ => first | rfl | exact parent
  | elems b es =>
    cases a with
    | measure i => exact length_base (measure_length parent)
    | _ => first | rfl | exact parent

private theorem fresh_bases (steps : List (StepR Ty)) (start : Option Sel) {sel : Sel}
    (fresh : steps.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) start = some sel) :
    basesTyped tc val s rt start steps = true := by
  have impossible (ss : List (StepR Ty)) :
      ss.foldl (fun o b => o.bind fun x => RowEdit.freshStep tc val s rt x b) none = none := by
    induction ss with
    | nil => rfl
    | cons b ss h => exact h
  induction steps generalizing start with
  | nil => rfl
  | cons a steps ih =>
    cases start with
    | none =>
      rw [impossible] at fresh
      contradiction
    | some z =>
      simp only [List.foldl_cons, Option.bind_some] at fresh
      have head : RowEdit.freshStep tc val s rt z a ≠ none := by
        intro missing
        rw [missing, impossible] at fresh
        contradiction
      have parent : RowEdit.parentFits tc s rt z a = true := by
        cases hp : RowEdit.parentFits tc s rt z a <;> simp_all [RowEdit.freshStep]
      have slot := slot_of_parent z a parent
      cases hf : formationStep tc val s z a with
      | none => simp [RowEdit.freshStep, parent, hf] at head
      | some w =>
        rw [show RowEdit.freshStep tc val s rt z a = some w by simp [RowEdit.freshStep, parent, hf]] at fresh
        have raw := (formation_ok hf).1
        rw [ov_step_some] at raw
        exact Bool.and_eq_true_iff.mpr ⟨slot, by rw [raw]; exact ih _ fresh⟩

/-- A captured prefix and the walk it was taken from have the same base. -/
private theorem slot_prefix {x walk : Sel} (pre : x.IsPrefix walk) (a : StepR Ty) :
    RowEdit.slotBase tc s rt walk a = RowEdit.slotBase tc s rt x a := by
  cases x with
  | one p =>
    cases walk with
    | one q => cases pre; rfl
    | elems => contradiction
  | elems p xs =>
    cases walk with
    | one => contradiction
    | elems q ys =>
      obtain ⟨rfl, _⟩ := pre
      cases a <;> rfl

/-- The steps formed from a captured prefix are typed along the full walk:
a checked step selects the same result there. -/
private theorem fresh_bases_prefix (steps : List (StepR Ty)) {x walk out : Sel}
    (pre : x.IsPrefix walk) (nd : .deref ∉ steps)
    (fresh : steps.foldl (fun o a => o.bind fun z => RowEdit.freshStep tc val s rt z a) (some x) = some out) :
    basesTyped tc val s rt (some walk) steps = true := by
  have impossible (ss : List (StepR Ty)) :
      ss.foldl (fun o b => o.bind fun z => RowEdit.freshStep tc val s rt z b) none = none := by
    induction ss with
    | nil => rfl
    | cons b ss h => exact h
  induction steps generalizing x walk with
  | nil => rfl
  | cons a steps ih =>
    have hd : a ≠ .deref := fun eq => nd (eq ▸ List.mem_cons_self)
    have tail : .deref ∉ steps := fun h => nd (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons, Option.bind_some] at fresh
    have head : RowEdit.freshStep tc val s rt x a ≠ none := by
      intro missing
      rw [missing, impossible] at fresh
      contradiction
    have parent : RowEdit.parentFits tc s rt x a = true := by
      cases hp : RowEdit.parentFits tc s rt x a with
      | true => rfl
      | false => exact (head (by simp [RowEdit.freshStep, hp])).elim
    cases hf : formationStep tc val s x a with
    | none => simp [RowEdit.freshStep, parent, hf] at head
    | some w =>
      rw [show RowEdit.freshStep tc val s rt x a = some w by simp [RowEdit.freshStep, parent, hf]] at fresh
      have raw := (formation_ok (formationStep_prefix pre hd hf)).1
      rw [ov_step_some] at raw
      exact Bool.and_eq_true_iff.mpr
        ⟨(slot_prefix pre a).trans (slot_of_parent x a parent), by rw [raw]; exact ih (x := w) (walk := w) (Sel.IsPrefix.refl w) tail fresh⟩

private theorem bases_append (head tail : List (StepR Ty)) (z : Option Sel)
    (first : basesTyped tc val s rt z head = true)
    (last : basesTyped tc val s rt (head.foldl (fun o a => o.bind fun x => selStep tc val s x a) z) tail = true) :
    basesTyped tc val s rt z (head ++ tail) = true := by
  induction head generalizing z with
  | nil => exact last
  | cons a head ih =>
    cases z with
    | none => simp [basesTyped] at first
    | some z =>
      have ⟨slot, rest⟩ := Bool.and_eq_true_iff.mp first
      exact Bool.and_eq_true_iff.mpr ⟨slot, ih _ rest last⟩

theorem formation_raw (steps : List (StepR Ty)) (z : Option Sel) {sel : Sel}
    (formed : steps.foldl (fun o a => o.bind fun x => formationStep tc val s x a) z = some sel) :
    steps.foldl (fun o a => o.bind fun x => selStep tc val s x a) z = some sel := by
  induction steps generalizing z with
  | nil => exact formed
  | cons a steps ih =>
    cases z with
    | none => rw [ov_formation_none] at formed; contradiction
    | some z =>
      simp only [List.foldl_cons, Option.bind_some] at formed ⊢
      cases h : formationStep tc val s z a with
      | none => rw [h, ov_formation_none] at formed; contradiction
      | some w =>
        have raw := (formation_ok h).1
        rw [ov_step_some] at raw
        rw [h] at formed
        rw [raw]
        exact ih _ formed

structure TypedLocation (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (rt : Root → Option Ty) (act : ActId) (G : TargetMap) (l : Loc Ty) (sel : Sel) : Prop where
  selection : RowComparison.Selected tc val s act G l sel
  known : l.knownTyped tc val s rt act = true
  resolved : l.suffixResolved
  suffix : match l with
    | .path _ => True
    | .cover _ id steps _ => basesTyped tc val s rt (G id) steps = true

variable {act : ActId} {G : TargetMap} {l : Loc Ty} {sel : Sel}

omit [DecidableEq Ty] in
/-- A reference selects places in a frozen value where its selection does. -/
theorem capture_frozen (sel : Sel) (ks : List Place) : (sel.capture ks).intoFrozen = sel.inFrozen := by
  cases sel <;> rfl

omit [DecidableEq Ty] in
theorem frozen_start {held : Held} (h : held.intoFrozen = true) :
    ∃ z : Sel, held = z.capture held.selectors ∧ z.inFrozen = true := by
  cases held with
  | owned => cases h
  | ref q ks => exact ⟨.one q, rfl, h⟩
  | range b es ks => exact ⟨.elems b es, rfl, h⟩

/-- A placed selection of elements holds slots of its base. -/
theorem placed_sibs {rt : Root → Option Ty} {want : Ty} {z : Sel}
    (placed : RowEdit.selectionPlaced tc s rt want z = true) : SibsO (some z) := by
  cases z with
  | one => trivial
  | elems b es =>
    have typed : RowEdit.selectionTyped tc s rt want (.elems b es) = true := by
      simpa [RowEdit.selectionPlaced] using placed
    cases hb : RowEdit.storageAt tc s rt b with
    | none => simp [RowEdit.selectionTyped, hb] at typed
    | some t =>
      simp only [RowEdit.selectionTyped, hb, Option.any_some, Bool.and_eq_true, beq_iff_eq] at typed
      exact (ov_range_ok typed.2).1

omit [DecidableEq Ty] in
/-- A range reference the store holds holds slots of its base. -/
theorem stored_sibs (wf : rangesWellFormed s = true) {r : Root} {z : Sel} {ks : List Place}
    (stored : s.root? r = some (z.capture ks)) : SibsO (some z) := by
  cases z with
  | one => trivial
  | elems b es => exact (ov_root_range wf stored).1

private theorem selects_held (sel : Sel) (ks : List Place) : (sel.capture ks).selects sel = true := by
  cases sel <;> simp [Sel.capture, Held.selects]

theorem TypedLocation.extend (h : TypedLocation tc val s rt act G l sel)
    {steps : List (StepR Ty)} {out : Sel} (nd : .deref ∉ steps)
    (fresh : steps.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some sel) = some out) :
    TypedLocation tc val s rt act G (l.extend steps) out := by
  have formed := RowEdit.fresh_fold steps _ fresh
  refine ⟨h.selection.extend nd formed, ?_, ?_, ?_⟩
  · cases l with
    | path p =>
      obtain ⟨walk, raw, captured⟩ := h.selection.exactPath
      change p.steps.foldl _ _ = some walk at raw
      change basesTyped tc val s rt (rootSel s act p.root) (p.steps ++ steps) = true
      exact bases_append p.steps steps (rootSel s act p.root) h.known
        (by rw [raw]; exact fresh_bases_prefix steps (Sel.matchesCapture_prefix captured) nd fresh)
    | cover => exact h.known
  · cases l with
    | path => trivial
    | cover anchor id tail _ =>
      exact fun mem => (List.mem_append.mp mem).elim h.resolved nd
  · cases l with
    | path => trivial
    | cover anchor id tail _ =>
      obtain ⟨start, map, _, full, walk, captured⟩ := h.selection.mapped
      have raw := formation_raw tail (some start) walk
      have head : basesTyped tc val s rt (G id) tail = true := h.suffix
      exact bases_append tail steps (G id) head
        (by rw [map, raw]; exact fresh_bases_prefix steps (Sel.matchesCapture_prefix captured) nd fresh)

/-- A placed selection lies outside every frozen value where the roots of such
values have no type. -/
theorem selection_outside {t : Ty} {sel : Sel} (closed : RowEdit.ClosedTypes rt)
    (placed : RowEdit.selectionPlaced tc s rt t sel = true) :
    ∀ q, q ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some q → q.root.isFrozen = false := by
  cases sel with
  | one p =>
    rintro q (hq | hq)
    · obtain rfl : q = p := by simpa [Sel.places] using hq
      exact closed.rooted (RowEdit.placed_of_selection placed).rooted
    · simp [Sel.base?] at hq
  | elems b es =>
    have typed : RowEdit.selectionTyped tc s rt t (.elems b es) = true := by
      simpa [RowEdit.selectionPlaced] using placed
    obtain ⟨_, _, base, _, _, _, slots⟩ := RowEdit.range_types typed
    rintro q (hq | hq)
    · exact closed.outside (slots q hq)
    · obtain rfl : b.toPlace = q := by simpa [Sel.base?] using hq
      exact closed.outside (RowEdit.storage_facts base).1

theorem TypedLocation.finish (h : TypedLocation tc val s rt act G l sel)
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (root : rootSel u act l.known.root = rootSel s act l.known.root)
    (out : ∀ q, q ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some q → q.root.isFrozen = false)
    {b : Body Ty} {holder : Holder Ty} {t : Ty} (decl : b.decl? holder.name = some (t, .ref))
    (typed : RowEdit.selectionTyped tc s rt t sel = true ∨
      (holder.targets.any (Loc.mayWord b) = true ∧ RowEdit.selectionPlaced tc s rt t sel = true))
    (member : l ∈ holder.targets)
    {ks : List Place} (stored : u.root? (.binding act holder.name) = some (sel.capture ks)) :
    RowSelection.Witness tc val act G u rt b holder ⟨sel.capture ks, sel.places, l⟩ := by
  have nd : .deref ∉ l.known.steps := fun mem => h.selection.resolved _ mem rfl
  have ⟨known, holds⟩ := known_eq same root nd out h.known h.selection.holds
  have targets : (sel.capture ks).targets = some sel.places := by cases sel <;> rfl
  have base : (sel.capture ks).base = sel.base? := by cases sel <;> rfl
  have selection : (sel.capture ks).sel? = some sel := by cases sel <;> rfl
  refine ⟨⟨stored, targets, member, by rwa [base], ?_, known⟩, ?_⟩
  · exact qualified_iff.mpr ⟨t, sel, decl, selection,
      by simpa only [selection_type_eq same, placed_type_eq same] using typed⟩
  · cases l with
    | path => rfl
    | cover anchor id tail _ =>
      obtain ⟨start, map, shape, full, before, captured⟩ := h.selection.mapped
      have slots : basesTyped tc val s rt (some start) tail = true := by
        have hs : basesTyped tc val s rt (G id) tail = true := h.suffix
        rwa [map] at hs
      have ⟨_, slots', after⟩ := walk_eq same tail (some start) h.resolved slots
      have next : stepsFrom tc val u start tail = some full := after.trans before
      simp only [Loc.typedBelow, Loc.readsBelow, map, shape, Bool.true_and, next, targets, base,
        Option.any_some, captured, slots']

theorem typed_holder {a : AState Ty} {b : Body Ty} {holder : Holder Ty}
    (good : Joins.Good (fun _ => True) a) (shared : targetsShared tc val s rt b act G a = true)
    (member : holder ∈ a.holders) (valid : holder.invalid = none) :
    HeldFrozen s act b holder ∨ ∃ l ∈ holder.targets, ∃ (sel : Sel) (ks : List Place),
      s.root? (.binding act holder.name) = some (sel.capture ks) ∧ TypedLocation tc val s rt act G l sel := by
  have hit := List.all_eq_true.mp shared holder member
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  cases found : s.root? (.binding act holder.name) with
  | none => simp [found] at hit
  | some held =>
    cases ht : held.targets with
    | none => simp [found, ht] at hit
    | some targets =>
      simp only [found, ht, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hit
      rcases hit with ⟨inside, ref⟩ | ⟨_, l, mem, ⟨holds, typed⟩, below⟩
      · exact .inl ⟨held, found, inside, ref⟩
      right
      have ⟨sel, ks, written, places, base⟩ :
          ∃ (sel : Sel) (ks : List Place), held = sel.capture ks ∧ sel.places = targets ∧
            sel.base? = held.base := by
        cases held with
        | owned => cases ht
        | ref q ks => exact ⟨.one q, ks, rfl, (Option.some.inj ht), rfl⟩
        | range b es ks => exact ⟨.elems b es, ks, rfl, (Option.some.inj ht), rfl⟩
      have paths := good.holders.paths holder member l mem
      refine ⟨l, mem, sel, ks, by rw [written], ⟨⟨paths.1, ?_, ?_⟩, typed, paths.suffix, ?_⟩⟩
      · rwa [places, base]
      · cases l with
        | path => trivial
        | cover anchor id tail _ =>
          have h := (Bool.and_eq_true_iff.mp below).1
          rw [written] at h
          simp only [Loc.readsBelow] at h
          cases map : G id with
          | none => simp [map] at h
          | some start =>
            cases walk : stepsFrom tc val s start tail with
            | none => simp [map, walk] at h
            | some out =>
              simp only [map, walk, Bool.and_eq_true, capture_targets, capture_base, Option.any_some] at h
              exact ⟨start, map, h.1, out, walk, h.2⟩
      · cases l with
        | path => trivial
        | cover => exact (Bool.and_eq_true_iff.mp below).2

private theorem no_steps (steps : List (StepR Ty)) :
    steps.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) none = none := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A walk of written steps that ends at a descriptor word has no step or
takes a measure. -/
theorem word_walk (steps : List (StepR Ty)) {start : Option Sel} {q : Place}
    (slots : SibsO start) (word : RowEdit.wordPos tc s rt q = true)
    (fresh : steps.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) start = some (.one q)) :
    steps = [] ∨ steps.any StepR.isMeasure = true := by
  induction steps generalizing start with
  | nil => exact .inl rfl
  | cons a steps ih =>
    right
    cases start with
    | none =>
      rw [no_steps] at fresh
      cases fresh
    | some z =>
      simp only [List.foldl_cons, Option.bind_some] at fresh
      cases next : RowEdit.freshStep tc val s rt z a with
      | none =>
        rw [next, no_steps] at fresh
        cases fresh
      | some y =>
        rw [next] at fresh
        rcases ih (RowEdit.fresh_slots slots next) fresh with rfl | later
        · rw [Option.some.inj fresh] at next
          obtain ⟨i, rfl⟩ := RowEdit.word_step slots next word
          simp [StepR.isMeasure]
        · simp [later]

end TypedWalk

omit [DecidableEq Ty] in
theorem direct_resolution {p : RPlace Ty} (nd : .deref ∉ p.steps) (b : Body Ty)
    (s : Store) (act : ActId) (step : Sel → StepR Ty → Option Sel) (refs : List (String × Option Sel)) :
    resolvePlaceWith step b s act refs p =
      p.steps.foldl (fun o a => o.bind fun x => step x a) (rootSel s act p.root) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding name =>
    cases steps with
    | nil => rfl
    | cons first rest => cases first <;> first | rfl | exact (nd List.mem_cons_self).elim
  | _ => rfl

omit [DecidableEq Ty] in
private theorem direct_location {a : AState Ty} {p : RPlace Ty} (nd : .deref ∉ p.steps) :
    resolve a p = [.path p] := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding name =>
    cases steps with
    | nil => rfl
    | cons first rest => cases first <;> first | rfl | exact (nd List.mem_cons_self).elim
  | _ => rfl

omit [DecidableEq Ty] in
theorem holder_shape {c : Ctx Ty} {p : RPlace Ty} {name : String} (hh : holderOf c p = some name) :
    ∃ rest, p = ⟨.binding name, .deref :: rest⟩ ∧ c.body.isRef name = true := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil => simp [holderOf] at hh
    | cons first rest =>
      cases first <;> try (simp [holderOf] at hh)
      by_cases isRef : c.body.isRef r = true
      · have eq : r = name := by simpa [holderOf, isRef] using hh
        exact ⟨rest, by rw [eq], eq ▸ isRef⟩
      · simp [isRef] at hh
  | _ => simp [holderOf] at hh

/-- A resolution through a reference variable is a walk from the selection the
variable holds. -/
theorem holder_walk {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
    {rt : Root → Option Ty} {refs : List (String × Option Sel)} {name : String} {steps : List (StepR Ty)}
    {z sel : Sel} {ks : List Place} (ref : c.body.isRef name = true)
    (stored : s.root? (.binding act name) = some (z.capture ks))
    (lookup : refs.lookup name = none ∨ refs.lookup name = some (some z))
    (fresh : RowEdit.fresh c val entry s rt act refs ⟨.binding name, .deref :: steps⟩ = some sel) :
    steps.foldl (fun o b => o.bind fun x => RowEdit.freshStep c.tc val s rt x b) (some z) = some sel := by
  have oldSel : (z.capture ks).sel? = some z := by cases z <;> rfl
  rcases lookup with missing | captured
  · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, ref, missing, stored, oldSel] using fresh
  · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, ref, captured] using fresh

/-- Which path was supplied by a written formation. An alias uses the
chosen incoming location, even when several alternatives would select
the same empty range. -/
inductive FromPath (prior : Holder Ty → Loc Ty → Prop) (c : Ctx Ty) (a : AState Ty) :
    RPlace Ty → Loc Ty → Prop where
  | direct {p} : holderOf c p = none → FromPath prior c a p (.path p)
  | through {name steps h l} :
      holderOf c ⟨.binding name, .deref :: steps⟩ = some name →
      a.holders.find? (·.name == name) = some h → h.invalid = none →
      l ∈ h.targets → prior h l →
      FromPath prior c a ⟨.binding name, .deref :: steps⟩ (l.extend steps)

/-- One typed location of a holder selects what its binding holds, outside
every frozen value. -/
def Chosen (prior : Holder Ty → Loc Ty → Prop) (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (rt : Root → Option Ty) (act : ActId) (G : TargetMap) (h : Holder Ty) : Prop :=
  ∃ l ∈ h.targets, prior h l ∧ ∃ (sel : Sel) (ks : List Place),
    s.root? (.binding act h.name) = some (sel.capture ks) ∧ sel.inFrozen = false ∧ TypedLocation tc val s rt act G l sel

/-- One typed choice per valid holder, read before all binders of an event. -/
def Choices (prior : Holder Ty → Loc Ty → Prop) (tc : TypeCells Ty) (val : Valuation) (s : Store)
    (rt : Root → Option Ty) (act : ActId) (G : TargetMap) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → Chosen prior tc val s rt act G h

/-- A written place that selects places outside every frozen value has a typed
location that selects them: the place starts outside them, at a reference
whose own location is typed or at a root. Only the reference it starts at needs
a chosen location. -/
private theorem source_chosen {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
    {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {sel : Sel}
    {refs : List (String × Option Sel)}
    {prior : Holder Ty → Loc Ty → Prop}
    (choice : ∀ name, holderOf c p = some name → ∀ h ∈ a.holders, h.name = name → h.invalid = none →
      Chosen prior c.tc val s rt act G h)
    (wf : rangesWellFormed s = true) (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (ready : FirstEvent.Ready c a p) (nd : .deref ∉ (writtenSteps c p).2)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel) (out : sel.inFrozen = false) :
    ∃ l ∈ resolve a p, FromPath prior c a p l ∧ TypedLocation c.tc val s rt act G l sel := by
  cases hh : holderOf c p with
  | none =>
    have hd : .deref ∉ p.steps := by simpa [writtenSteps, hh] using nd
    have roots : rootSel (formationStore entry s act p.root) act p.root = rootSel s act p.root := by
      cases hr : p.root with
      | refParam name =>
        have set : rootSel (s.setRoot (.binding act (entryName name)) (entry.root? (.binding act (entryName name))))
            act (.refParam name) = rootSel entry act (.refParam name) := by
          simp only [rootSel, Store.root?_setRoot_self]
        simpa only [formationStore, hr] using set.trans (saved name hr)
      | _ => rfl
    unfold RowEdit.fresh at fresh
    rw [direct_resolution hd, roots] at fresh
    have fresh : p.steps.foldl (fun o a => o.bind fun x => RowEdit.freshStep c.tc val s rt x a)
        (rootSel s act p.root) = some sel := by
      cases start : rootSel s act p.root with
      | none =>
        rw [start, RowEdit.freshFold_none] at fresh
        cases fresh
      | some x =>
        rw [start] at fresh
        have sibs : SibsO (some x) := start ▸ (ov_root_sibs (act := act) wf p.root).1
        exact (RowEdit.freshFold_closed agree _ sibs out fresh).2
    have concrete := RowComparison.direct (G := G) hd (RowEdit.fresh_fold _ _ fresh)
    exact ⟨.path p, by simp [direct_location hd], .direct hh, concrete, fresh_bases _ _ fresh, trivial, trivial⟩
  | some name =>
    obtain ⟨holder, found, valid⟩ := ready.1 name hh
    have named : holder.name = name := by simpa using List.find?_some found
    obtain ⟨l, hm, chosen, old, ks, stored, _, witness⟩ :=
      choice name hh holder (List.mem_of_find?_eq_some found) named valid
    rw [named] at stored
    obtain ⟨steps, rfl, ref⟩ := holder_shape hh
    have no : .deref ∉ steps := by simpa [writtenSteps, hh] using nd
    have suffix := (RowEdit.freshFold_closed agree _ (stored_sibs wf stored) out
      (holder_walk ref stored (lookup _ _ _ rfl stored) fresh)).2
    refine ⟨l.extend steps, ?_, .through hh found valid hm chosen, witness.extend no suffix⟩
    simpa [resolve, found] using (List.mem_map.mpr ⟨l, hm, rfl⟩ :
      l.extend steps ∈ holder.targets.map (·.extend steps))

theorem chosen_source {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
    {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {sel : Sel}
    {refs : List (String × Option Sel)}
    {prior : Holder Ty → Loc Ty → Prop} (choices : Choices prior c.tc val s rt act G a)
    (wf : rangesWellFormed s = true) (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (ready : FirstEvent.Ready c a p) (nd : .deref ∉ (writtenSteps c p).2)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel) (out : sel.inFrozen = false) :
    ∃ l ∈ resolve a p, FromPath prior c a p l ∧ TypedLocation c.tc val s rt act G l sel :=
  source_chosen (fun _ _ h mem _ valid => choices h mem valid) wf agree ready nd saved lookup fresh out

/-- The location of a written place, where the references may also lead into
frozen values. -/
theorem source_location {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
    {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {sel : Sel}
    {refs : List (String × Option Sel)}
    (good : Joins.Good (fun _ => True) a) (shared : targetsShared c.tc val s rt c.body act G a = true)
    (wf : rangesWellFormed s = true) (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (ready : FirstEvent.Ready c a p) (nd : .deref ∉ (writtenSteps c p).2)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel) (out : sel.inFrozen = false) :
    ∃ l ∈ resolve a p, TypedLocation c.tc val s rt act G l sel := by
  obtain ⟨l, hl, _, typed⟩ := source_chosen (prior := fun _ _ => True) (fun name hh h mem named valid => by
    rcases typed_holder good shared mem valid with ⟨held, stored, inside, _⟩ | ⟨l, hm, rest⟩
    · obtain ⟨z, eq, inside⟩ := frozen_start inside
      obtain ⟨steps, rfl, ref⟩ := holder_shape hh
      rw [named, eq] at stored
      have walk := holder_walk ref stored (lookup _ _ _ rfl stored) fresh
      rw [RowEdit.freshFold_frozen (stored_sibs wf stored) inside walk] at out
      cases out
    · obtain ⟨z, ks, stored, witness⟩ := rest
      obtain ⟨steps, rfl, ref⟩ := holder_shape hh
      rw [named] at stored
      exact ⟨l, hm, trivial, z, ks, by rw [named]; exact stored,
        (RowEdit.freshFold_closed agree _ (stored_sibs wf stored) out
          (holder_walk ref stored (lookup _ _ _ rfl stored) fresh)).1, witness⟩) wf agree ready nd saved lookup fresh out
  exact ⟨l, hl, typed⟩

/-- A written place with no step into a frozen value selects outside every
frozen value, where the reference it starts at does. -/
theorem chosen_outside {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
    {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {sel : Sel}
    {refs : List (String × Option Sel)}
    {prior : Holder Ty → Loc Ty → Prop} (choices : Choices prior c.tc val s rt act G a)
    (wf : rangesWellFormed s = true)
    (ready : FirstEvent.Ready c a p) (nd : .deref ∉ (writtenSteps c p).2)
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel)
    (direct : .content ∉ p.steps) (root : ∀ name, p.root ≠ .refParam name) : sel.inFrozen = false := by
  cases hh : holderOf c p with
  | none =>
    have hd : .deref ∉ p.steps := by simpa [writtenSteps, hh] using nd
    unfold RowEdit.fresh at fresh
    rw [direct_resolution hd] at fresh
    have shape : formationStore entry s act p.root = s := by
      cases hr : p.root with
      | refParam name => exact (root name hr).elim
      | _ => rfl
    rw [shape] at fresh
    have walk := formation_raw _ _ (RowEdit.fresh_fold _ _ fresh)
    cases start : rootSel s act p.root with
    | none =>
      rw [start, RowEdit.freshFold_none] at fresh
      cases fresh
    | some x =>
      rw [start] at walk
      rw [ov_fold_side wf (start ▸ (ov_root_sibs (act := act) wf p.root).1) hd direct walk]
      cases hr : p.root with
      | refParam name => exact (root name hr).elim
      | binding name =>
        rw [hr] at start
        obtain rfl := Option.some.inj start
        rfl
      | constant name =>
        rw [hr] at start
        obtain rfl := Option.some.inj start
        rfl
      | state name =>
        rw [hr] at start
        simp only [rootSel] at start
        split at start
        · obtain rfl := Option.some.inj start
          rfl
        · cases start
  | some name =>
    obtain ⟨holder, found, valid⟩ := ready.1 name hh
    have named : holder.name = name := by simpa using List.find?_some found
    obtain ⟨_, _, _, old, ks, stored, out, _⟩ := choices holder (List.mem_of_find?_eq_some found) valid
    rw [named] at stored
    obtain ⟨steps, rfl, ref⟩ := holder_shape hh
    have no : .deref ∉ steps := by simpa [writtenSteps, hh] using nd
    have walk := formation_raw _ _ (RowEdit.fresh_fold _ _ (holder_walk ref stored (lookup _ _ _ rfl stored) fresh))
    exact (ov_fold_side wf (stored_sibs wf stored) no (fun h => direct (List.mem_cons_of_mem _ h)) walk).trans out

/-- What a holder read through a written place holds. A range's places are the
slots of its base, and a reference outside every frozen value is typed. -/
theorem held_start {c : Ctx Ty} {val : Valuation} {s : Store} {act : ActId} {rt : Root → Option Ty}
    {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {name : String}
    (shared : targetsShared c.tc val s rt c.body act G a = true) (wf : rangesWellFormed s = true)
    (ready : ∀ name, holderOf c p = some name → FirstEvent.Valid a.holders name)
    (hh : holderOf c p = some name) :
    ∃ holder z ks, a.holders.find? (·.name == name) = some holder ∧
      s.root? (.binding act name) = some (z.capture ks) ∧ SibsO (some z) ∧
      (z.inFrozen = true ∨ ∃ t l, l ∈ holder.targets ∧
        (RowEdit.selectionTyped c.tc s rt t z = true ∨ holder.targets.any (Loc.mayWord c.body) = true)) := by
  obtain ⟨holder, found, valid⟩ := ready name hh
  have hit := List.all_eq_true.mp shared holder (List.mem_of_find?_eq_some found)
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  have named : holder.name = name := by simpa using List.find?_some found
  rw [named] at hit
  cases stored : s.root? (.binding act name) with
  | none => simp [stored] at hit
  | some held =>
    cases ht : held.targets with
    | none => simp [stored, ht] at hit
    | some ts =>
      simp only [stored, ht, Bool.or_eq_true, Bool.and_eq_true] at hit
      rcases hit with ⟨inside, _⟩ | hit
      · obtain ⟨z, eq, inside⟩ := frozen_start inside
        rw [eq] at stored
        exact ⟨holder, z, held.selectors, found, congrArg some eq, stored_sibs wf stored, .inl inside⟩
      obtain ⟨l, member, _⟩ := List.any_eq_true.mp hit.2
      obtain ⟨t, z, _, sel, typed⟩ := qualified_iff.mp hit.1
      have eq : held = z.capture held.selectors := by
        cases held <;> simp [Held.sel?] at sel
        all_goals subst z; rfl
      rw [eq] at stored
      exact ⟨holder, z, held.selectors, found, congrArg some eq, stored_sibs wf stored,
        .inr ⟨t, l, member, typed.imp id And.left⟩⟩

/-- A written place has a location which may be a descriptor word where it
writes a measure, and where the reference variable it names holds a word. -/
theorem ends_marked {c : Ctx Ty} {val : Valuation} {s : Store} {act : ActId} {rt : Root → Option Ty}
    {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {q : Place}
    (shared : targetsShared c.tc val s rt c.body act G a = true) (wf : rangesWellFormed s = true)
    (outside : ∀ name (z : Sel) ks, holderOf c p = some name → s.root? (.binding act name) = some (z.capture ks) →
      z.inFrozen = false)
    (ready : ∀ name, holderOf c p = some name → FirstEvent.Valid a.holders name)
    (nd : .deref ∉ (writtenSteps c p).2)
    (ends : (writtenSteps c p).2.any StepR.isMeasure = true ∨
      ∃ name, holderOf c p = some name ∧
        (s.root? (.binding act name)).bind Held.sel? = some (.one q) ∧ RowEdit.wordPos c.tc s rt q = true) :
    (resolve a p).any (Loc.mayWord c.body) = true := by
  cases hh : holderOf c p with
  | none =>
    have hd : .deref ∉ p.steps := by simpa [writtenSteps, hh] using nd
    rcases ends with measured | ⟨_, held, _⟩
    · have measured : p.steps.any StepR.isMeasure = true := by simpa [writtenSteps, hh] using measured
      simp [direct_location hd, Loc.mayWord, Loc.throughMeasure, measured]
    · rw [hh] at held
      cases held
  | some name =>
    obtain ⟨holder, z, ks, found, stored, _, inside | ⟨t, l, member, typed⟩⟩ := held_start shared wf ready hh
    · rw [outside name z ks hh stored] at inside
      cases inside
    obtain ⟨steps, rfl, ref⟩ := holder_shape hh
    have targets : resolve a ⟨.binding name, .deref :: steps⟩ = holder.targets.map (·.extend steps) := by
      simp [resolve, found]
    rw [targets, List.any_map]
    rcases ends with measured | ⟨name', held, root, word⟩
    · have measured : steps.any StepR.isMeasure = true := by simpa [writtenSteps, hh] using measured
      exact List.any_eq_true.mpr ⟨l, member, by simp [mayWord_extend, measured]⟩
    · obtain rfl : name = name' := Option.some.inj (hh.symm.trans held)
      have eq : z = .one q := by
        rw [stored, Option.bind_some] at root
        cases z with
        | one => simpa [Sel.capture, Held.sel?] using root
        | elems => simp [Sel.capture, Held.sel?] at root
      subst eq
      rcases typed with typed | mark
      · simp only [RowEdit.selectionTyped, beq_iff_eq, RowEdit.wordPos_untyped word] at typed
        cases typed
      · obtain ⟨l', member', mark⟩ := List.any_eq_true.mp mark
        exact List.any_eq_true.mpr ⟨l', member', by simp [mayWord_extend, mark]⟩

/-- A written place that selects a descriptor word has a location which may
select one: a written measure marks each of its locations, and with no
measure it is a reference whose holder has the mark. The steps are checked in
the store `now`, and `s` is the store of the boundary, where the place selects
the same. -/
theorem source_marked {c : Ctx Ty} {val : Valuation} {entry s now : Store} {act : ActId}
    {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {q : Place}
    {refs : List (String × Option Sel)}
    (shared : targetsShared c.tc val s rt c.body act G a = true) (wf : rangesWellFormed s = true)
    (outside : ∀ name (z : Sel) ks, holderOf c p = some name → s.root? (.binding act name) = some (z.capture ks) →
      z.inFrozen = false)
    (ready : ∀ name, holderOf c p = some name → FirstEvent.Valid a.holders name) (nd : .deref ∉ (writtenSteps c p).2)
    (written : ∀ name, p.root ≠ .refParam name)
    (slotted : ∀ name, holderOf c p = some name → SibsO ((now.root? (.binding act name)).bind Held.sel?))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry now rt' act refs p = some (.one q))
    (word : RowEdit.wordPos c.tc now rt' q = true)
    (held : ∀ name, holderOf c p = some name → (writtenSteps c p).2 = [] →
      (s.root? (.binding act name)).bind Held.sel? = some (.one q))
    (here : RowEdit.wordPos c.tc s rt q = true) :
    (resolve a p).any (Loc.mayWord c.body) = true := by
  have notRoot (r : Root) : q ≠ ⟨r, []⟩ := by
    rintro rfl
    simp [RowEdit.wordPos] at word
  refine ends_marked (q := q) shared wf outside ready nd ?_
  cases hh : holderOf c p with
  | none =>
    have hd : .deref ∉ p.steps := by simpa [writtenSteps, hh] using nd
    unfold RowEdit.fresh at fresh
    rw [direct_resolution hd] at fresh
    have starts : SibsO (rootSel (formationStore entry now act p.root) act p.root) ∧
        rootSel (formationStore entry now act p.root) act p.root ≠ some (.one q) := by
      cases hr : p.root with
      | refParam name => exact (written name hr).elim
      | binding x =>
        exact ⟨trivial, fun eq => notRoot _ (Sel.one.inj (Option.some.inj eq)).symm⟩
      | constant x =>
        exact ⟨trivial, fun eq => notRoot _ (Sel.one.inj (Option.some.inj eq)).symm⟩
      | state x =>
        simp only [formationStore, rootSel]
        split
        · exact ⟨trivial, fun eq => notRoot _ (Sel.one.inj (Option.some.inj eq)).symm⟩
        · exact ⟨trivial, by simp⟩
    rcases word_walk p.steps starts.1 word fresh with nil | measured
    · rw [nil] at fresh
      exact (starts.2 fresh).elim
    · exact .inl (by simpa [writtenSteps, hh] using measured)
  | some name =>
    obtain ⟨_, z, ks, _, stored, slots, _⟩ := held_start shared wf ready hh
    have same := held name hh
    obtain ⟨steps, rfl, ref⟩ := holder_shape hh
    have steps_eq : (writtenSteps c ⟨.binding name, .deref :: steps⟩).2 = steps := by simp [writtenSteps, hh]
    rw [steps_eq] at same ⊢
    have ends : steps = [] ∨ steps.any StepR.isMeasure = true := by
      rcases lookup _ _ _ rfl stored with missing | captured
      · refine word_walk (tc := c.tc) (val := val) (s := now) (rt := rt') steps (slotted name hh) word ?_
        simpa [RowEdit.fresh, resolvePlaceWith, formationStore, ref, missing] using fresh
      · refine word_walk (tc := c.tc) (val := val) (s := now) (rt := rt') steps slots word ?_
        simpa [RowEdit.fresh, resolvePlaceWith, formationStore, ref, captured] using fresh
    exact ends.symm.imp id fun nil => ⟨name, rfl, same nil, here⟩

/-- The reference variable a written place starts at holds a selection. -/
theorem held_sel {c : Ctx Ty} {val : Valuation} {s : Store} {act : ActId} {rt : Root → Option Ty}
    {G : TargetMap} {a : AState Ty} {p : RPlace Ty}
    (shared : targetsShared c.tc val s rt c.body act G a = true) (wf : rangesWellFormed s = true)
    (ready : ∀ name, holderOf c p = some name → FirstEvent.Valid a.holders name) :
    ∀ name, holderOf c p = some name → ∃ x, (s.root? (.binding act name)).bind Held.sel? = some x := by
  intro name hh
  obtain ⟨_, z, ks, _, stored, _⟩ := held_start shared wf ready hh
  exact ⟨z, by rw [stored]; cases z <;> rfl⟩

omit [DecidableEq Ty] in
/-- The elements a written place starts at are slots of one base. -/
theorem start_sibs {c : Ctx Ty} {entry s : Store} {act : ActId} {p : RPlace Ty} {x : Sel}
    {refs : List (String × Option Sel)} (wf : rangesWellFormed s = true)
    (held : ∀ name, holderOf c p = some name → ∃ x, (s.root? (.binding act name)).bind Held.sel? = some x)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (lookup : ∀ (name : String) (x : Sel), (s.root? (.binding act name)).bind Held.sel? = some x →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (start : RowOperands.startSel c (formationStore entry s act p.root) act refs p = some x) : SibsO (some x) := by
  unfold RowOperands.startSel at start
  cases hh : holderOf c p with
  | none =>
    simp only [hh] at start
    have roots : rootSel (formationStore entry s act p.root) act p.root = rootSel s act p.root := by
      cases hr : p.root with
      | refParam name =>
        have set : rootSel (s.setRoot (.binding act (entryName name)) (entry.root? (.binding act (entryName name))))
            act (.refParam name) = rootSel entry act (.refParam name) := by
          simp only [rootSel, Store.root?_setRoot_self]
        simpa only [formationStore, hr] using set.trans (saved name hr)
      | _ => rfl
    rw [roots] at start
    exact start ▸ (ov_root_sibs (act := act) wf p.root).1
  | some name =>
    obtain ⟨z, stored⟩ := held name hh
    obtain ⟨steps, rfl, _⟩ := holder_shape hh
    have sibs := RowComparison.stored_sibs wf stored
    rcases lookup name z stored with missing | captured
    · simp only [hh, missing, formationStore, stored] at start
      exact start ▸ sibs
    · simp only [hh, captured] at start
      exact start ▸ sibs

/-- `source_marked` where the steps are checked in the boundary's own store,
by a typing that agrees outside the frozen values. -/
theorem source_marked_here {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
    {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {q : Place}
    {refs : List (String × Option Sel)}
    (shared : targetsShared c.tc val s rt c.body act G a = true) (wf : rangesWellFormed s = true)
    (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (ready : ∀ name, holderOf c p = some name → FirstEvent.Valid a.holders name) (nd : .deref ∉ (writtenSteps c p).2)
    (written : ∀ name, p.root ≠ .refParam name)
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some (.one q)) (nf : q.root.isFrozen = false)
    (word : RowEdit.wordPos c.tc s rt q = true) :
    (resolve a p).any (Loc.mayWord c.body) = true := by
  have walk : ∀ name z ks, holderOf c p = some name → s.root? (.binding act name) = some (z.capture ks) →
      (writtenSteps c p).2.foldl (fun o b => o.bind fun x => RowEdit.freshStep c.tc val s rt' x b) (some z) =
        some (.one q) := by
    intro name z ks hh stored
    obtain ⟨steps, rfl, ref⟩ := holder_shape hh
    have steps_eq : (writtenSteps c ⟨.binding name, .deref :: steps⟩).2 = steps := by simp [writtenSteps, hh]
    rw [steps_eq]
    exact holder_walk ref stored (lookup _ _ _ rfl stored) fresh
  have oldSel (z : Sel) (ks : List Place) : (z.capture ks).sel? = some z := by cases z <;> rfl
  refine source_marked shared wf ?_ ready nd written ?_ lookup fresh
    ((RowEdit.wordPos_root (agree _ nf)).trans word) ?_ word
  · intro name z ks hh stored
    cases inside : z.inFrozen with
    | false => rfl
    | true =>
      have there := RowEdit.freshFold_frozen (stored_sibs wf stored) inside (walk name z ks hh stored)
      rw [show (Sel.one q).inFrozen = false from nf] at there
      cases there
  · intro name hh
    obtain ⟨_, z, ks, _, stored, slots, _⟩ := held_start shared wf ready hh
    rw [stored, Option.bind_some, oldSel]
    exact slots
  · intro name hh nil
    obtain ⟨_, z, ks, _, stored, _⟩ := held_start shared wf ready hh
    have same := walk name z ks hh stored
    rw [nil] at same
    rw [stored, Option.bind_some, oldSel]
    exact same

section Conclusion

variable {C P : Type} [Code C P] {d : RowInput C P Ty}

/-- The reference variable an event binds is declared as one. -/
theorem binding_declared {d : RowRun C P Ty} {e : Ev Ty} {name : String} (ev : e ∈ d.node.evs)
    (member : name ∈ e.boundRefs) : ∃ t, d.b.decl? name = some (t, .ref) := by
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole ev)).1
  cases e with
  | formRef x p =>
    have eq : name = x := by simpa [Ev.boundRefs] using member
    subst x
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | formRange x p lo hi =>
    have eq : name = x := by simpa [Ev.boundRefs] using member
    subst x
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | formEntries x m keys i =>
    have eq : name = x := by simpa [Ev.boundRefs] using member
    subst x
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | selectRef p v bs =>
    obtain ⟨⟨x, i⟩, mem, eq⟩ := List.mem_map.mp member
    change x = name at eq
    subst x
    simp only [evTyped, Bool.and_eq_true] at typed
    have checks := typed.2
    split at checks
    · try simp only [Bool.and_eq_true] at checks
      have check := List.all_eq_true.mp checks.2 (name, i) mem
      split at check <;> first | contradiction | exact ⟨_, ‹_›⟩
    · contradiction
  | _ => simp [Ev.boundRefs] at member

theorem binding_untyped {e : Ev Ty} {s : Store} {name : String} (ev : e ∈ d.node.evs)
    (member : name ∈ e.boundRefs) : d.R.rootTy d.st.frames s (.binding d.f.act name) = none := by
  obtain ⟨t, decl⟩ := binding_declared (d := d.toRowRun) ev member
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  simp [SeqRun.rootTy, stackRootTy, frames, d.point, d.body, decl]

private theorem binding_user_name {e : Ev Ty} {name : String} (ev : e ∈ d.node.evs)
    (member : name ∈ e.boundRefs) : machineName name = false := by
  have inNames : name ∈ e.names := by cases e <;> simp_all [Ev.boundRefs, Ev.names]
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  have h : name ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨d.whole, List.mem_of_getElem? d.atWhole, List.mem_flatMap.mpr ⟨e, d.mem_whole ev, inNames⟩⟩
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 name (List.mem_append.mpr (.inr h))

/-- The program's atomic binders are distinct from the references bound by any event. -/
theorem binder_not_atomic_run {row : RowRun C P Ty} {e : Ev Ty} {name : String} (ev : e ∈ row.node.evs)
    (member : name ∈ e.boundRefs) : name ∉ row.b.atomicBinders := by
  have form := row.reached.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  have shape := List.all_eq_true.mp form.2.2.1 row.b (List.mem_of_getElem? row.body)
  simp only [Body.atomicsFormed, Bool.and_eq_true] at shape
  have node := List.all_eq_true.mp shape.1.1.2 row.whole (List.mem_of_getElem? row.atWhole)
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp node e (row.mem_whole ev))).2
  simpa using List.all_eq_true.mp check name member

theorem binder_not_atomic {e : Ev Ty} {name : String} (ev : e ∈ d.node.evs)
    (member : name ∈ e.boundRefs) : name ∉ d.b.atomicBinders :=
  binder_not_atomic_run (row := d.toRowRun) ev member

/-- A root at an object's state is at the binding of an atomic statement of
the body. -/
def StateRoot (b : Body Ty) (r : SRoot) : Prop := ∀ name, r = .state name → name ∈ b.atomicBinders

private theorem event_state_root {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat} {b : Body Ty} {e : Ev Ty}
    {node : Node Ty} (calls : callsTyped tc prog = true) (body : prog[fn]? = some b) (hn : node ∈ b.nodes)
    (he : e ∈ node.evs) : Joins.FormationRoot (StateRoot b) e := by
  have typed := (callsTyped_at calls body hn he).1
  cases e <;> try exact True.intro
  case atomicBegin x p guard =>
    intro y named name eq
    cases eq
    exact Body.mem_atomicBinders.mpr ⟨node, hn, _, he, named⟩
  case selectRef p v bs =>
    have check := (Bool.and_eq_true_iff.mp typed).2
    split at check
    · intro name root
      exact (Creation.typed_root ‹_› name root).elim
    · contradiction
  all_goals
    simp only [evTyped] at typed
    split at typed
    · intro name root
      exact (Creation.typed_root ‹_› name root).elim
    · contradiction

/-- The analysis's state after events of a node names a statement's state only
through that statement's binding. -/
theorem good_after {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {fn j : Nat}
    {b : Body Ty} {node : Node Ty} {input : AState Ty} (checked : accepted tc pr prog = true)
    (formed : programFormed tc pr prog = true) (calls : callsTyped tc prog = true) (body : prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (ins : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some input))
    {pre : List (Ev Ty)} (inside : ∀ e ∈ pre, e ∈ node.evs) :
    Joins.Good (StateRoot b) (pre.foldl (fun s e => (evStep (ctxAt tc (pr fn) b j) s e).1) input) := by
  obtain ⟨_, pass⟩ := Joins.final_pass_for checked formed body (by simp [StateRoot])
    fun _ hn _ he => event_state_root calls body hn he
  have hj := (List.getElem?_eq_some_iff.mp atNode).1
  rw [(pass.atNode hj).before] at ins
  have start : Joins.Good (StateRoot b) input := Option.some.inj (Option.some.inj ins) ▸ (pass.goodAt hj).1
  refine Joins.fold_inv (fun a : AState Ty => Joins.Good (StateRoot b) a) start fun a h ev mem => ?_
  have hm : ev ∈ ((b.nodes[j]?).getD {}).evs := by rw [atNode]; exact inside ev mem
  exact h.event _ ev (pass.formed.2 j hj ev hm)

/-- The same of the state before an event of a row's node. -/
theorem state_good {d : RowRun C P Ty} {pre : List (Ev Ty)} (hp : pre <+: d.node.evs) :
    Joins.Good (StateRoot d.b) (d.captures pre).input := by
  rw [(d.capturePositions pre).2.2.1]
  exact good_after d.reached.1.1 d.reached.1.2.1 d.reached.1.2.2.2.1 d.body d.atWhole
    (Realized.ins_of_stateAt d.body d.state) fun _ mem => d.mem_whole (hp.subset mem)

private theorem state_root_of_formation {pre : List (Ev Ty)} {e : Ev Ty} {name : String}
    {p : RPlace Ty} {l : Loc Ty} (hp : pre <+: d.node.evs) (ev : e ∈ d.node.evs)
    (formed : e.formedPlace d.context name = some p) (loc : l ∈ resolve (d.captures pre).input p) :
    StateRoot d.b l.known.root := by
  have good := state_good (d := d.toRowRun) hp
  have direct : StateRoot d.b p.root := by
    have hr := event_state_root d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole ev)
    cases e with
    | formRef x q =>
      by_cases same : (x == name) = true
      · simp only [Ev.formedPlace, same, ite_true, Option.some.injEq] at formed
        exact formed ▸ hr
      · simp [Ev.formedPlace, same] at formed
    | formRange x q lo hi =>
      by_cases same : (x == name) = true
      · simp only [Ev.formedPlace, same, ite_true] at formed
        obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.mp formed
        exact eq ▸ hr
      · simp [Ev.formedPlace, same] at formed
    | formEntries x q keys i =>
      by_cases same : (x == name) = true
      · simp only [Ev.formedPlace, same, ite_true, Option.some.injEq] at formed
        exact formed ▸ hr
      · simp [Ev.formedPlace, same] at formed
    | selectRef q tag bs =>
      obtain ⟨⟨_, i⟩, _, eq⟩ := Option.map_eq_some_iff.mp formed
      subst p
      exact hr
    | _ => cases formed
  rw [Joins.known_root]
  exact good.resolve_root direct loc

/-- A location of a valid reference in the state before an event of the
node, rooted at an object's state, is rooted at the binding of an atomic
statement. -/
theorem state_root_at {pre : List (Ev Ty)} {h : Holder Ty} {l : Loc Ty} (hp : pre <+: d.node.evs)
    (member : h ∈ (d.captures pre).input.holders) (loc : l ∈ h.targets) :
    ∀ name, l.known.root = .state name → name ∈ d.b.atomicBinders := by
  have hroot := ((state_good (d := d.toRowRun) hp).holders.paths h member l loc).root
  intro name hn
  apply hroot name
  have same : l.root = l.known.root := by cases l <;> rfl
  rw [same, hn]

private theorem symbolic_root_kept {pre : List (Ev Ty)} {e : Ev Ty} {s u : Store} {name : String}
    {p : RPlace Ty} {l : Loc Ty} (hp : pre <+: d.node.evs) (ev : e ∈ d.node.evs)
    (formed : e.formedPlace d.context name = some p) (loc : l ∈ resolve (d.captures pre).input p)
    (kept : ∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → u.root? r = s.root? r) :
    rootSel u d.f.act l.known.root = rootSel s d.f.act l.known.root := by
  cases root : l.known.root with
  | refParam name =>
    have unchanged := kept (.binding d.f.act (entryName name)) (by
      intro n hn eq
      have same := (Root.binding.inj eq).2
      have user := binding_user_name ev hn
      rw [← same, Creation.entry_machine] at user
      contradiction)
    simp only [rootSel, unchanged]
  | state name =>
    have binder := state_root_of_formation hp ev formed loc name root
    have unchanged := kept (.binding d.f.act name) (by
      intro n hn eq
      have same := (Root.binding.inj eq).2
      exact binder_not_atomic ev hn (same ▸ binder))
    simp only [rootSel, unchanged]
  | _ => rfl

private theorem findSome_eq {α β : Type} {f g : α → Option β} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.findSome?_cons, same x List.mem_cons_self,
      ih (fun y hm => same y (List.mem_cons_of_mem _ hm))]

private theorem find_eq {α : Type} {f g : α → Bool} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.find?_cons, same x List.mem_cons_self,
      ih (fun y hm => same y (List.mem_cons_of_mem _ hm))]

/-- Within a stack, only its current frame can own a binding at the
current activation. Its atomic binders are disjoint from this event's. -/
theorem root_types_kept {e : Ev Ty} {s u : Store} (ev : e ∈ d.node.evs)
    (unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f)
    (kept : ∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → u.root? r = s.root? r) :
    d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s := by
  funext r
  cases r <;> try rfl
  case state o =>
    unfold SeqRun.rootTy stackRootTy
    apply findSome_eq
    intro g hg
    cases hb : (d.R.nodeOf g.point).bind (fun (fn, _) => d.R.prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply find_eq
        intro x atomic
        rw [kept (.binding g.act x)]
        intro name member eq
        obtain ⟨act, same⟩ := Root.binding.inj eq
        have frame := unique g hg act
        subst g
        have body : b = d.b := by simpa [d.point, d.body] using hb.symm
        subst b
        exact binder_not_atomic ev member (same ▸ atomic)
      rw [eq]

omit [DecidableEq Ty] in
private theorem fold_none (f : Sel → StepR Ty → Option Sel) (steps : List (StepR Ty)) :
    steps.foldl (fun (acc : Option Sel) s => acc.bind fun sel => f sel s) none = none := by
  induction steps with
  | nil => rfl
  | cons a steps ih => exact ih

omit [DecidableEq Ty] in
/-- A walk that resolves a place starting at a reference parameter's root
finds that root holding a reference. -/
theorem refParam_present {step : Sel → StepR Ty → Option Sel} {b : Body Ty} {st : Store}
    {act : ActId} {refs : List (String × Option Sel)} {p : RPlace Ty} {sel : Sel} {name : String}
    (h : resolvePlaceWith step b st act refs p = some sel) (root : p.root = .refParam name) :
    rootSel st act (.refParam name) ≠ none := by
  rcases p with ⟨r, steps⟩
  change r = .refParam name at root
  subst root
  intro empty
  change steps.foldl (fun (acc : Option Sel) s => acc.bind fun sel => step sel s)
    (rootSel st act (.refParam name)) = some sel at h
  rw [empty, fold_none step steps] at h
  cases h

end Conclusion

section Records

private theorem recordSel_capture (sel : Sel) : recordSel sel.places sel.base? = some sel := by
  cases sel <;> rfl

private theorem boundSoFar_unbound {act : ActId} {name : String} {added : List RowEvent}
    (unbound : ∀ ts base, RowEvent.refBind (.binding act name) ts base ∉ added) :
    (boundSoFar act added).lookup name = none := by
  induction added with
  | nil => rfl
  | cons ev es ih =>
    have tail : ∀ ts base, RowEvent.refBind (.binding act name) ts base ∉ es :=
      fun ts base h => unbound ts base (List.mem_cons_of_mem _ h)
    have head : (boundSoFar act [ev]).lookup name = none := by
      cases ev with
      | access a v => rfl
      | refBind r ts base =>
        cases r with
        | binding a x =>
          by_cases ha : a = act
          · subst ha
            by_cases hx : x = name
            · subst hx
              exact (unbound ts base List.mem_cons_self).elim
            · have miss : (name == x) = false := by simp [Ne.symm hx]
              simp [boundSoFar, List.lookup, miss]
          · simp [boundSoFar, ha]
        | _ => rfl
    have split : boundSoFar act (ev :: es) = boundSoFar act es ++ boundSoFar act [ev] :=
      boundSoFar_append act [ev] es
    rw [split, cert_lookup_append_none (ih tail)]
    exact head

private theorem ofWrite_unbound (a : Access) (p : Place) (v : Held) (act : ActId) (name : String)
    (other : p ≠ ⟨.binding act name, []⟩) :
    (boundSoFar act (RowEvent.ofWrite a p v)).lookup name = none := by
  apply boundSoFar_unbound
  intro ts base mem
  rcases p with ⟨root, path⟩
  cases path with
  | cons i rest => simp [RowEvent.ofWrite] at mem
  | nil =>
    cases ht : v.targets with
    | none => simp [RowEvent.ofWrite, ht] at mem
    | some targets =>
      simp [RowEvent.ofWrite, ht] at mem
      have same := mem.1
      subst same
      exact other rfl

/-- After one instruction, a reference a binding holds is the one the
instruction's own records bound there, or it was held before and the records
leave its name alone. -/
private theorem advance_newest {P : Type} {reach : StrandReach} {row next : Row P}
    {s t : Store} {a : Access} {added : List RowEvent}
    (adv : RowAdvance reach row s a added next t)
    (claims : ∀ a value, RowEvent.access a value ∈ added → a.claim = true →
      (value.bind Held.targets).isNone = true)
    (act : ActId) (name : String) {sel : Sel} {ks : List Place}
    (held : t.root? (.binding act name) = some (sel.capture ks)) :
    (s.root? (.binding act name) = some (sel.capture ks) ∧ (boundSoFar act added).lookup name = none) ∨
      (boundSoFar act added).lookup name = some (some sel) := by
  have ht : (sel.capture ks).targets = some sel.places := by cases sel <;> rfl
  have hb : (sel.capture ks).base = sel.base? := by cases sel <;> rfl
  cases adv with
  | read => exact .inl ⟨held, rfl⟩
  | consume _ _ _ put =>
    rcases reference_after_put put held ht with before | ⟨_, eq⟩
    · exact .inl ⟨before, rfl⟩
    · cases eq
  | @write p v nxt s a t ha hd put =>
    by_cases same : a.place = ⟨.binding act name, []⟩
    · rw [same, Store.put_root] at put
      have stored : t = s.setRoot (.binding act name) (some v) := (Option.some.inj put).symm
      subst stored
      rw [Store.root?_setRoot_self] at held
      have hv : v = sel.capture ks := Option.some.inj held
      subst hv
      right
      rw [same]
      simp [RowEvent.ofWrite, ht, hb, Held.support, boundSoFar, recordSel_capture]
    · rcases reference_after_put put held ht with before | ⟨eq, _⟩
      · exact .inl ⟨before, ofWrite_unbound a a.place v act name same⟩
      · exact absurd eq same
  | @claim p u k s a old value t ha hd hg hu hp =>
    cases value with
    | none =>
      cases hp
      exact .inl ⟨held, rfl⟩
    | some new =>
      rcases reference_after_put hp held ht with before | ⟨_, eq⟩
      · exact .inl ⟨before, rfl⟩
      · have hnew : new = sel.capture ks := Option.some.inj eq
        subst hnew
        have hclaim : a.claim = true := by rw [ha]
        have hnone := claims a (some (sel.capture ks)) List.mem_cons_self hclaim
        simp [ht] at hnone

/-- The newest record of a binding in a row prefix binds the reference the
binding holds, so a lookup in the records finds it or finds nothing. -/
theorem prefix_newest {P : Type} {reach : StrandReach} {start row : Row P}
    {initial s : Store} {prior : List RowEvent}
    (path : RowPrefix reach start initial row s prior)
    (claims : ∀ a value, RowEvent.access a value ∈ prior → a.claim = true →
      (value.bind Held.targets).isNone = true)
    (act : ActId) (name : String) {sel : Sel} {ks : List Place}
    (held : s.root? (.binding act name) = some (sel.capture ks)) :
    (boundSoFar act prior).lookup name = none ∨ (boundSoFar act prior).lookup name = some (some sel) := by
  induction path with
  | entry => exact .inl rfl
  | step prev adv ih =>
    rcases advance_newest adv (fun a value h => claims a value (List.mem_append.mpr (.inr h))) act name held with
      ⟨before, unbound⟩ | here
    · rw [boundSoFar_append, cert_lookup_append_none unbound]
      exact ih (fun a value h => claims a value (List.mem_append.mpr (.inl h))) before
    · rw [boundSoFar_append, cert_lookup_append_some here]
      exact .inr rfl

/-- A fresh step refuses a second dereference, even on an operand
that binds no new reference. The one leading dereference of a holder
is resolved by its lookup before any steps run. -/
theorem fresh_suffix {c : Ctx Ty} {val : Valuation} {entry s : Store}
    {rt : Root → Option Ty} {act : ActId} {refs : List (String × Option Sel)}
    {p : RPlace Ty} {sel : Sel}
    (fresh : RowEdit.fresh c val entry s rt act refs p = some sel) :
    .deref ∉ (writtenSteps c p).2 := by
  let step := RowEdit.freshStep c.tc val s rt
  have checked (steps : List (StepR Ty)) (start : Option Sel)
      (ok : steps.foldl (fun acc a => acc.bind fun x => step x a) start = some sel) :
      .deref ∉ steps := by
    induction steps generalizing start with
    | nil => simp
    | cons a steps ih =>
      rw [List.foldl_cons] at ok
      intro member
      rcases List.mem_cons.mp member with eq | rest
      · subst a
        have no : (start.bind fun x => step x .deref) = none := by
          cases start with
          | none => rfl
          | some x => cases x <;> rfl
        rw [no, fold_none] at ok
        contradiction
      · exact ih _ ok rest
  rcases p with ⟨root, steps⟩
  unfold RowEdit.fresh resolvePlaceWith at fresh
  cases root with
  | refParam | constant | state => exact checked steps _ fresh
  | binding r =>
    cases steps with
    | nil => simp [writtenSteps]
    | cons a rest =>
      cases a <;> try exact checked _ _ fresh
      by_cases ref : c.body.isRef r = true
      · simp only [ref, ↓reduceIte] at fresh
        simp only [writtenSteps, holderOf, ref, ↓reduceIte]
        exact checked rest _ fresh
      · simp only [ite_eq_right ref] at fresh
        simp only [writtenSteps, holderOf, ite_eq_right ref]
        exact checked _ _ fresh

/-- Range references are well formed at each boundary of a row. -/
theorem boundary_ranges {C P : Type} [Code C P] {d : RowInput C P Ty}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) :
    rangesWellFormed s = true := by
  obtain ⟨tail, ht⟩ := cut.1
  have le : (d.captures pre).accesses ≤ (RowEvent.accesses d.events).length := by
    have hx := (d.capturePositions pre).2.1
    rw [d.access_count, ← ht, (d.capturePositions pre).2.2.2 tail, List.length_append, ← hx]
    exact Nat.le_add_right _ _
  exact (Bool.and_eq_true_iff.mp (RowPrefixReferencesProof.held_at_cut d d.toRowRun.source_records le
    (d.position_of_boundary pre s prior cut).2.2.2.1)).2

/-- Compare a freshly resolved operand against the common target map
at its event boundary. Here the execution supplies the preceding
reference records directly, including bindings made in this node. -/
theorem boundary_selection {C P : Type} [Code C P] {d : RowInput C P Ty}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} {p : RPlace Ty} {sel : Sel}
    {G : TargetMap} {a : AState Ty} (cut : d.boundary pre s prior)
    (good : Joins.Good (fun _ => True) a)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G a = true)
    (ready : FirstEvent.Ready d.context a p)
    (roots : ∀ name, rootSel s d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name))
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesAfter s prior p)
      d.f.act (boundSoFar d.f.act prior) p = some sel) (out : sel.inFrozen = false) :
    ∃ l ∈ resolve a p, RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l sel := by
  obtain ⟨_, path, _⟩ := cut.2.2
  obtain ⟨l, member, loc⟩ := source_location (c := d.context) (entry := d.m.store)
    (refs := boundSoFar d.f.act prior) good shared (boundary_ranges cut) (fun _ => d.typesAfter_of) ready
    (fresh_suffix fresh)
    (fun n _ => (roots n).symm)
    (fun name _ _ _ held => prefix_newest path (d.cut_claims cut) d.f.act name held) fresh out
  exact ⟨l, member, loc.selection⟩

/-- Before a fresh operand, the execution's reference records agree
with the holder that the boundary witness selects. -/
theorem bound_lookup {C P : Type} [Code C P] {d : RowInput C P Ty}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} {name : String} {sel : Sel}
    (cut : d.boundary pre s prior)
    (held : (s.root? (.binding d.f.act name)).bind Held.sel? = some sel) :
    (boundSoFar d.f.act prior).lookup name = none ∨
      (boundSoFar d.f.act prior).lookup name = some (some sel) := by
  obtain ⟨v, get, selects⟩ := Option.bind_eq_some_iff.mp held
  have eq : v = sel.capture v.selectors := by
    cases v <;> simp [Held.sel?] at selects
    all_goals subst sel; rfl
  rw [eq] at get
  obtain ⟨_, path, _⟩ := cut.2.2
  exact prefix_newest path (d.cut_claims cut) d.f.act name get

/-- The selection that holds a place outside every frozen value lies outside
them: it is checked alike at the declared types, from its start on. -/
theorem closed_fresh {C P : Type} [Code C P] {d : RowInput C P Ty}
    {s : Store} {refs : List (String × Option Sel)} {p : RPlace Ty} {sel : Sel} {rt' : Root → Option Ty}
    (wf : rangesWellFormed s = true)
    (lookup : ∀ (name : String) (x : Sel), (s.root? (.binding d.f.act name)).bind Held.sel? = some x →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (agree : ∀ r : Root, r.isFrozen = false → rt' r = d.R.rootTy d.st.frames s r)
    (held : ∀ name, holderOf d.context p = some name →
      ∃ x, (s.root? (.binding d.f.act name)).bind Held.sel? = some x)
    (roots : ∀ name, p.root = .refParam name →
      rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name))
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s rt' d.f.act refs p = some sel)
    {q : Place} (mem : q ∈ sel.places) (nf : q.root.isFrozen = false) :
    sel.inFrozen = false ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act refs p = some sel := by
  have starts : ∀ x, RowOperands.startSel d.context (formationStore d.m.store s d.f.act p.root) d.f.act
      refs p = some x → SibsO (some x) := fun x =>
    start_sibs (c := d.context) (entry := d.m.store) (refs := refs) wf held roots lookup
  have sibs : SibsO (some sel) := by
    have walk := fresh
    unfold RowEdit.fresh at walk
    rw [RowOperands.resolve_split] at walk
    cases start : RowOperands.startSel d.context (formationStore d.m.store s d.f.act p.root) d.f.act refs p with
    | none =>
      rw [start, RowEdit.freshFold_none] at walk
      cases walk
    | some x =>
      rw [start] at walk
      exact RowEdit.freshFold_sibs _ (starts x start) walk
  have out := (ov_place_frozen sibs mem).symm.trans nf
  exact ⟨out, (RowEdit.fresh_closed agree starts out fresh).1⟩

/-- So is it at an event's boundary. -/
theorem boundary_fresh {C P : Type} [Code C P] {d : RowInput C P Ty}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} {p : RPlace Ty} {sel : Sel} {rt' : Root → Option Ty}
    (cut : d.boundary pre s prior)
    (agree : ∀ r : Root, r.isFrozen = false → rt' r = d.R.rootTy d.st.frames s r)
    (held : ∀ name, holderOf d.context p = some name →
      ∃ x, (s.root? (.binding d.f.act name)).bind Held.sel? = some x)
    (roots : ∀ name, p.root = .refParam name →
      rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name))
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s rt' d.f.act (boundSoFar d.f.act prior) p =
      some sel) {q : Place} (mem : q ∈ sel.places) (nf : q.root.isFrozen = false) :
    sel.inFrozen = false ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s)
        d.f.act (boundSoFar d.f.act prior) p = some sel :=
  closed_fresh (boundary_ranges cut) (fun _ _ => bound_lookup cut) agree held roots fresh mem nf

/-- So does the location of a place it selects that is of no frozen value. -/
theorem boundary_place {C P : Type} [Code C P] {d : RowInput C P Ty}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} {p : RPlace Ty} {sel : Sel} {q : Place}
    {G : TargetMap} {a : AState Ty} (cut : d.boundary pre s prior)
    (good : Joins.Good (fun _ => True) a)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G a = true)
    (ready : FirstEvent.Ready d.context a p)
    (roots : ∀ name, rootSel s d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name))
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesAfter s prior p)
      d.f.act (boundSoFar d.f.act prior) p = some sel) (mem : q ∈ sel.places) (nf : q.root.isFrozen = false) :
    ∃ l ∈ resolve a p, RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l sel := by
  exact boundary_selection cut good shared ready roots fresh (boundary_fresh cut
    (fun _ => d.typesAfter_of) (held_sel shared (boundary_ranges cut) ready.1) (fun n _ => (roots n).symm) fresh mem nf).1

/-- A captured lookup at any event boundary agrees with a reference
held there. The name need not have a binding event in this node. -/
theorem boundary_lookup {C P : Type} [Code C P] {d : RowInput C P Ty}
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} {name : String} {sel : Sel}
    (cut : d.boundary pre s prior)
    (held : (s.root? (.binding d.f.act name)).bind Held.sel? = some sel) :
    (d.captures pre).refs.lookup name = none ∨
      (d.captures pre).refs.lookup name = some (some sel) := by
  by_cases missing : (d.captures pre).refs.lookup name = none
  · exact .inl missing
  have occurs (xs : List (RefCapture Ty))
      (found : (xs.map (fun b => (b.name, b.formed.map fun (_, z, _) => z))).lookup name ≠ none) :
      name ∈ xs.map RefCapture.name := by
    induction xs with
    | nil => exact (found rfl).elim
    | cons b xs ih =>
      by_cases hn : name = b.name
      · simp [hn]
      · have miss : (name == b.name) = false :=
          Bool.eq_false_iff.mpr (fun eq => hn (beq_iff_eq.mp eq))
        simp only [List.map_cons, List.lookup, miss] at found
        exact List.mem_cons_of_mem _ (ih found)
  have written : name ∈ d.node.evs.flatMap Ev.boundRefs := by
    have mem := occurs (d.captures pre).rev missing
    have names := nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre
    have within : name ∈ pre.flatMap Ev.boundRefs := by
      rw [← names]
      simpa only [nodeCaptures, List.map_reverse, List.mem_reverse, RowRun.captures] using mem
    obtain ⟨tail, eq⟩ := cut.1
    rw [← eq, List.flatMap_append]
    exact List.mem_append_left _ within
  rw [← d.toRowRun.written_lookup (x := name) cut written]
  exact bound_lookup (d := d) cut held

end Records

section Binding

variable {C P : Type} [Code C P] {d : RowInput C P Ty}

private theorem event_formed {e : Ev Ty} (he : e ∈ d.node.evs) : e.referentFormed d.context = true := by
  have allowed := d.toRowRun.binding_formed
  simp only [nodeFormed, Bool.and_eq_true] at allowed
  exact List.all_eq_true.mp allowed.1.2 e he

theorem event_clean {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) :
    (evStep d.context (d.captures pre).input e).2 = [] := by
  have yes := event_not_rejected d.reached.1.1 d.nodeAtRow pre e _ (d.whole_split split)
  rwa [(d.capturePositions pre).2.2.1]

private theorem slot_written_resolved {c : Ctx Ty} {p : RPlace Ty} {t : Ty}
    (typed : stepsTyped c.tc c.body (p.extend [.part t .last]) = true) :
    .deref ∉ (writtenSteps c p).2 := by
  let full := p.extend [.part t .last]
  have slot : full.steps.any StepR.isSlot = true :=
    List.any_eq_true.mpr ⟨.part t .last, by simp [full, RPlace.extend], rfl⟩
  have all : (List.range full.steps.length).all (slotStepTyped c.tc c.body full) = true := by
    have checked : stepsTyped c.tc c.body full = true := typed
    simp only [stepsTyped, slot, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true] at checked
    exact checked.2
  have atDeref (i : Nat) (hi : p.steps[i]? = some .deref) :
      i = 0 ∧ ∃ x, p.root = .binding x ∧ c.body.isRef x = true := by
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have fullAt : full.steps[i]? = some .deref := by
      simpa only [full, RPlace.extend, List.getElem?_append_left lt] using hi
    have checked := List.all_eq_true.mp all i (List.mem_range.mpr
      (show i < full.steps.length by simpa [full, RPlace.extend] using Nat.lt_succ_of_lt lt))
    unfold slotStepTyped at checked
    rw [fullAt] at checked
    cases hb : c.body.placeTy c.tc (full.take i) with
    | none => simp [hb] at checked
    | some u =>
      simp only [hb, Bool.and_eq_true, beq_iff_eq] at checked
      refine ⟨checked.1, ?_⟩
      cases hr : p.root <;> simp [full, RPlace.extend, hr] at checked
      case binding x => exact ⟨x, rfl, checked.2⟩
  cases hh : holderOf c p with
  | none =>
    intro hm
    have mem : .deref ∈ p.steps := by simpa [writtenSteps, hh] using hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨rfl, x, root, ref⟩ := atDeref i hi
    have hasHolder : holderOf c p = some x := by
      rcases p with ⟨r, steps⟩
      change r = .binding x at root
      subst r
      cases steps with
      | nil => simp at hi
      | cons first rest =>
        have eq : first = .deref := Option.some.inj hi
        subst first
        simp [holderOf, ref]
    simp [hasHolder] at hh
  | some x =>
    cases hs : p.steps with
    | nil => simp [writtenSteps, hs, hh]
    | cons first rest =>
      intro hm
      have mem : .deref ∈ rest := by simpa [writtenSteps, hh, hs] using hm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
      have next : p.steps[i + 1]? = some .deref := by simpa [hs] using hi
      have zero := (atDeref (i + 1) next).1
      omega

theorem take_checked {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    (events : d.node.evs = pre ++ .pop p dest :: post) :
    accessRejection d.context (d.captures pre).input p = none := by
  have clean := event_clean (d := d) events
  cases h : accessRejection d.context (d.captures pre).input p with
  | none => rfl
  | some reject => simp [evStep, popStep, h] at clean

/-- Resolve the window of a checked take in the store at the event boundary,
using the reference bindings recorded by that execution prefix. -/
theorem take_location {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    {s : Store} {prior : List RowEvent} {G : TargetMap} {q : Place} {t : Ty}
    (events : d.node.evs = pre ++ .pop p dest :: post)
    (boundary : d.boundary pre s prior) (type : d.b.placeTy d.R.tc p = some t)
    (roots : ∀ name, rootSel s d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesAfter s prior p) d.f.act
      (boundSoFar d.f.act prior) p = some (.one q)) (nf : q.root.isFrozen = false) :
    ∃ l ∈ resolve (d.captures pre).input p, l.selectsUnder d.R.tc (d.R.val d.m d.f) s d.f.act G (.one q) := by
  have ready := FirstEvent.access (take_checked (d := d) events)
  have mem : .pop p dest ∈ d.node.evs := by simp [events]
  have checked := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole mem)).1
  have typed : stepsTyped d.context.tc d.context.body (p.extend [.part t .last]) = true := by
    change stepsTyped d.R.tc d.b (p.extend [.part t .last]) = true
    simp only [evTyped, type, Bool.and_eq_true] at checked
    exact checked.1
  have good := RowEdit.prefix_good (d := d.toRowRun) boundary.1
  obtain ⟨row, path, _⟩ := boundary.2.2
  have lookup (name : String) (sel : Sel) (ks : List Place) (_ : p.root = .binding name)
      (stored : s.root? (.binding d.f.act name) = some (sel.capture ks)) :
      (boundSoFar d.f.act prior).lookup name = none ∨ (boundSoFar d.f.act prior).lookup name = some (some sel) :=
    prefix_newest path (d.cut_claims boundary) d.f.act name stored
  obtain ⟨l, member, hl⟩ := source_location (c := d.context) good shared (boundary_ranges boundary)
    (fun _ => d.typesAfter_of) ready (slot_written_resolved typed) (fun name _ => (roots name).symm) lookup fresh nf
  refine ⟨l, member, ?_, hl.selection.holds, ?_⟩
  · simpa [RPlace.hasDeref] using show .deref ∉ l.known.steps from fun h => hl.selection.resolved _ h rfl
  · cases l with
    | path => trivial
    | cover p id ss _ => exact ⟨hl.resolved, hl.selection.mapped⟩

/-- A place outside every frozen value is formed at its declared type. -/
private theorem source_declared {s : Store} {rt rt' : Root → Option Ty} {tc : TypeCells Ty} {b : Body Ty}
    {p : RPlace Ty} {t : Ty} {sel : Sel} (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (out : sel.inFrozen = false) : sourcePlaced tc s rt' b p t sel = sourcePlaced tc s rt b p t sel := by
  unfold sourcePlaced
  rw [RowEdit.selectionTyped_root (agree _ out), RowEdit.selectionPlaced_root (agree _ out)]

/-- What the event's check recorded about one binder's formation. -/
theorem binding_formation {pre : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    {holder : Holder Ty} (forms : d.formations pre e s prior) (bound : holder.name ∈ e.boundRefs) :
    ∃ (p : RPlace Ty) (sel : Sel) (reads : List (Nat × Place)) (t : Ty),
      e.formedPlace d.context holder.name = some p ∧
      captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e holder.name =
        some (s, sel, reads) ∧
      resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel ∧
      d.b.decl? holder.name = some (t, .ref) ∧
      sourcePlaced d.R.tc s (d.typesIn s (d.captures pre) p) d.b p t sel = true ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
        (d.captures pre).refs p = some sel := by
  obtain ⟨p, sel, reads, place, capture, _, _, ⟨t, decl, layout⟩, fresh, _⟩ := forms _ bound
  obtain ⟨q, placeQ, resolved⟩ := capture_selection_place capture
  have eqq : q = p := Option.some.inj (placeQ.symm.trans place)
  rw [eqq] at resolved
  exact ⟨p, sel, reads, t, place, capture, resolved, decl, layout, fresh⟩

/-- The formed place's source: the holder's targets, the validity of the
source holder it starts through and that the written steps pass no
reference. -/
theorem binding_ready {pre post : List (Ev Ty)} {e : Ev Ty} {holder : Holder Ty} {p : RPlace Ty}
    (split : d.node.evs = pre ++ e :: post)
    (member : holder ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : holder.name ∈ e.boundRefs) (place : e.formedPlace d.context holder.name = some p) :
    holder.targets = resolve (d.captures pre).input p ∧
      FirstEvent.Ready d.context (d.captures pre).input p ∧ .deref ∉ (writtenSteps d.context p).2 := by
  have he : e ∈ d.node.evs := by simp [split]
  have typed : evTyped d.context.tc d.R.prog d.fn d.context.body e = true :=
    (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  exact (formed_source (c := d.context) (a := (d.captures pre).input) typed (event_formed (d := d) he)
    (event_clean (d := d) split) member bound place).2

/-- One location of the source in the incoming state, typed there. -/
private theorem chosen_binding_location {pre : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {p : RPlace Ty} {sel : Sel}
    (before : d.boundary pre s prior) (he : e ∈ d.node.evs)
    {tracks : Holder Ty → Loc Ty → Prop}
    (choices : Choices tracks d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G (d.captures pre).input)
    (bound : holder.name ∈ e.boundRefs)
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel) (out : sel.inFrozen = false)
    (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (noDeref : .deref ∉ (writtenSteps d.context p).2) :
    ∃ l ∈ resolve (d.captures pre).input p,
      FromPath tracks d.context (d.captures pre).input p l ∧
      TypedLocation d.context.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G l sel := by
  have source : holder.name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  have saved : ∀ name, p.root = .refParam name →
      rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name) :=
    fun name root => d.entry_root_agrees before source (refParam_present resolved root)
  obtain ⟨row, path, _⟩ := before.2.2
  have lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding d.f.act name) = some (x.capture ks) →
      (d.captures pre).refs.lookup name = none ∨ (d.captures pre).refs.lookup name = some (some x) := by
    intro name x ks root stored
    rw [← d.written_lookup before source]
    exact prefix_newest path (d.cut_claims before) d.f.act name stored
  exact chosen_source (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
    choices (boundary_ranges before) (fun _ => d.typesIn_of) ready noDeref saved lookup fresh out

/-- What a written formation with no step into a frozen value selects lies
outside every frozen value, where each valid reference before it does. -/
private theorem chosen_binding_outside {pre : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {p : RPlace Ty} {sel : Sel}
    (before : d.boundary pre s prior) (he : e ∈ d.node.evs)
    {tracks : Holder Ty → Loc Ty → Prop}
    (choices : Choices tracks d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G (d.captures pre).input)
    (bound : holder.name ∈ e.boundRefs)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel)
    (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (noDeref : .deref ∉ (writtenSteps d.context p).2)
    (direct : .content ∉ p.steps) (start : ∀ name, p.root ≠ .refParam name) : sel.inFrozen = false := by
  have source : holder.name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  obtain ⟨row, path, _⟩ := before.2.2
  refine chosen_outside (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
    choices (boundary_ranges before) ready noDeref ?_ fresh direct start
  intro name x ks root stored
  rw [← d.written_lookup before source]
  exact prefix_newest path (d.cut_claims before) d.f.act name stored

private theorem binding_location {pre : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {p : RPlace Ty} {sel : Sel}
    (before : d.boundary pre s prior) (he : e ∈ d.node.evs)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (bound : holder.name ∈ e.boundRefs)
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel) (out : sel.inFrozen = false)
    (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (noDeref : .deref ∉ (writtenSteps d.context p).2) :
    ∃ l ∈ resolve (d.captures pre).input p,
      TypedLocation d.context.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G l sel := by
  have good := RowEdit.prefix_good (d := d.toRowRun) before.1
  have source : holder.name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  have saved : ∀ name, p.root = .refParam name →
      rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name) :=
    fun name root => d.entry_root_agrees before source (refParam_present resolved root)
  obtain ⟨row, path, _⟩ := before.2.2
  have lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding d.f.act name) = some (x.capture ks) →
      (d.captures pre).refs.lookup name = none ∨ (d.captures pre).refs.lookup name = some (some x) := by
    intro name x ks root stored
    rw [← d.written_lookup before source]
    exact prefix_newest path (d.cut_claims before) d.f.act name stored
  exact source_location (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
    good shared (boundary_ranges before) (fun _ => d.typesIn_of) ready noDeref saved lookup fresh out

/-- What an event forms is a part of its type, or the new holder may refer to
a descriptor word. -/
private theorem binding_layout {pre : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {p : RPlace Ty} {sel : Sel} {t : Ty}
    (before : d.boundary pre s prior) (he : e ∈ d.node.evs)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (bound : holder.name ∈ e.boundRefs)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel) (out : sel.inFrozen = false)
    (targets : holder.targets = resolve (d.captures pre).input p)
    (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (noDeref : .deref ∉ (writtenSteps d.context p).2)
    (layout : sourcePlaced d.R.tc s (d.R.rootTy d.st.frames s) d.b p t sel = true) :
    RowEdit.selectionTyped d.R.tc s (d.R.rootTy d.st.frames s) t sel = true ∨
      (holder.targets.any (Loc.mayWord d.b) = true ∧
        RowEdit.selectionPlaced d.R.tc s (d.R.rootTy d.st.frames s) t sel = true) := by
  rcases Bool.or_eq_true_iff.mp layout with typed | marked
  · exact .inl typed
  obtain ⟨start, layout⟩ := Bool.and_eq_true_iff.mp marked
  by_cases saved : ∃ y, p.root = .refParam y
  · obtain ⟨y, root⟩ := saved
    refine .inr ⟨?_, layout⟩
    rw [targets]
    have only : resolve (d.captures pre).input p = [.path p] := by simp [resolve, root]
    simpa [only, root] using start
  have written : ∀ y, p.root ≠ .refParam y := fun y eq => saved ⟨y, eq⟩
  cases sel with
  | elems b es => exact .inl (by rwa [selectionPlaced_elems] at layout)
  | one q =>
    rcases selectionPlaced_one.mp layout with typed | ⟨_, word⟩
    · exact .inl (by simp [RowEdit.selectionTyped, typed])
    refine .inr ⟨?_, layout⟩
    have source : holder.name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
    obtain ⟨row, path, _⟩ := before.2.2
    rw [targets]
    have lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
        s.root? (.binding d.f.act name) = some (x.capture ks) →
        (d.captures pre).refs.lookup name = none ∨ (d.captures pre).refs.lookup name = some (some x) := by
      intro name x ks root stored
      rw [← d.written_lookup before source]
      exact prefix_newest path (d.cut_claims before) d.f.act name stored
    exact source_marked_here (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
      shared (boundary_ranges before) (fun _ => d.typesIn_of) ready.1 noDeref written lookup fresh out word

/-- A place an event reads its keys from resolves, in the state before the
event, to a location typed there that selects what the event reads. -/
theorem selecting_location {pre : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    {G : TargetMap} {name : String} {p : RPlace Ty} {sel : Sel}
    (before : d.boundary pre s prior) (he : e ∈ d.node.evs)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (bound : name ∈ e.boundRefs)
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel) (out : sel.inFrozen = false)
    (ready : FirstEvent.Ready d.context (d.captures pre).input p) :
    ∃ l ∈ resolve (d.captures pre).input p,
      RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l sel ∧
        l.knownTyped d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act = true ∧
        ∀ a t suf crossed, l = .cover a t suf crossed →
          basesTyped d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) (G t) suf = true := by
  have good := RowEdit.prefix_good (d := d.toRowRun) before.1
  have source : name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  have saved : ∀ name, p.root = .refParam name →
      rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name) :=
    fun name root => d.entry_root_agrees before source (refParam_present resolved root)
  obtain ⟨row, path, _⟩ := before.2.2
  have lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding d.f.act name) = some (x.capture ks) →
      (d.captures pre).refs.lookup name = none ∨ (d.captures pre).refs.lookup name = some (some x) := by
    intro name x ks _ stored
    rw [← d.written_lookup before source]
    exact prefix_newest path (d.cut_claims before) d.f.act name stored
  obtain ⟨l, hl, typed⟩ := source_location (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
    good shared (boundary_ranges before) (fun _ => d.typesIn_of) ready (fresh_suffix fresh) saved lookup fresh out
  refine ⟨l, hl, typed.selection, typed.known, ?_⟩
  rintro a t suf _ rfl
  exact typed.suffix

/-- The next store keeps every other root and holds the new reference
in the binder. -/
private theorem binding_stored {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store}
    {prior later : List RowEvent} {holder : Holder Ty} {sel : Sel} {reads : List (Nat × Place)}
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (records : d.sourceRecords) (split : d.node.evs = pre ++ e :: post)
    (bound : holder.name ∈ e.boundRefs)
    (capture : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e
      holder.name = some (s, sel, reads)) :
    (∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → u.root? r = s.root? r) ∧
      u.root? (.binding d.f.act holder.name) = some (sel.capture
        (captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e holder.name)) := by
  obtain ⟨kept, writes, _⟩ := binding_lookups split bound before after records
  obtain ⟨actual, observed, rec, stored⟩ := writes holder.name bound
  have eq : actual = sel := congrArg (fun x : Store × Sel × List (Nat × Place) => x.2.1)
    (Option.some.inj (rec.symm.trans capture))
  subst actual
  exact ⟨kept, stored⟩

/-- The location chosen in the incoming state witnesses the new holder in
the next store. -/
private theorem binding_finish {pre : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {p : RPlace Ty} {sel : Sel} {l : Loc Ty} {t : Ty}
    (before : d.boundary pre s prior) (he : e ∈ d.node.evs)
    (place : e.formedPlace d.context holder.name = some p)
    (chosen : l ∈ resolve (d.captures pre).input p) (mem : l ∈ holder.targets)
    (witness : TypedLocation d.context.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G l sel)
    (decl : d.b.decl? holder.name = some (t, .ref))
    (layout : RowEdit.selectionTyped d.R.tc s (d.R.rootTy d.st.frames s) t sel = true ∨
      (holder.targets.any (Loc.mayWord d.b) = true ∧
        RowEdit.selectionPlaced d.R.tc s (d.R.rootTy d.st.frames s) t sel = true))
    (kept : ∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → u.root? r = s.root? r)
    {ks : List Place} (stored : u.root? (.binding d.f.act holder.name) = some (sel.capture ks))
    (unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f) :
    RowSelection.Witness d.R.tc (d.R.val d.m d.f) d.f.act G u (d.R.rootTy d.st.frames u) d.b holder
      ⟨sel.capture ks, sel.places, l⟩ := by
  have sameTypes := root_types_kept (d := d) he unique kept
  have same : ∀ r, (d.R.rootTy d.st.frames s r).isSome = true → u.root? r = s.root? r := by
    intro r ht
    apply kept r
    intro n hn eq
    rw [eq, binding_untyped (d := d) he hn] at ht
    simp at ht
  have roots := symbolic_root_kept before.1 he place chosen kept
  rw [sameTypes]
  exact witness.finish same roots (selection_outside (fun _ => rfl) (layout.elim placed_of_typed And.right))
    decl layout mem stored

/-- The coherent witness after a binding event for one new holder. -/
theorem binding_witness {pre : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    {G : TargetMap} {holder : Holder Ty}
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (forms : d.formations pre e s prior) (records : d.sourceRecords)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : holder ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : holder.name ∈ e.boundRefs)
    (unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f) :
    ∃ (p : RPlace Ty) (sel : Sel), e.formedPlace d.context holder.name = some p ∧
      resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel ∧
      (HeldFrozen u d.f.act d.b holder ∨ ∃ w : RowSelection Ty,
        w.loc ∈ resolve (d.captures pre).input p ∧ w.held.selects sel = true ∧
          w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G u (d.R.rootTy d.st.frames u) d.b holder) := by
  obtain ⟨post, events⟩ := after.1
  have split : d.node.evs = pre ++ e :: post := by simpa [List.append_assoc] using events.symm
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨p, sel, reads, t, place, capture, resolved, decl, layout, fresh⟩ := binding_formation forms bound
  obtain ⟨targets, ready, noDeref⟩ := binding_ready split member bound place
  obtain ⟨kept, stored⟩ := binding_stored before after records split bound capture
  refine ⟨p, sel, place, resolved, ?_⟩
  cases out : sel.inFrozen with
  | true => exact .inl ⟨_, stored, (capture_frozen sel _).trans out, by simp [Body.isRef, decl]⟩
  | false =>
    rw [source_declared (fun _ => d.typesIn_of) out] at layout
    obtain ⟨l, chosen, witness⟩ := binding_location before he shared bound resolved fresh out ready noDeref
    have mem : l ∈ holder.targets := by
      rw [targets]
      exact chosen
    exact .inr ⟨⟨_, sel.places, l⟩, chosen, selects_held sel _,
      binding_finish before he place chosen mem witness decl
        (binding_layout before he shared bound fresh out targets ready noDeref layout) kept stored unique⟩

/-- The roots a placed selection reaches are declared. -/
private theorem selection_roots_typed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty}
    {sel : Sel} (placed : RowEdit.selectionPlaced tc s rt t sel = true) :
    ∀ q ∈ sel.places, (rt q.root).isSome = true := by
  intro q hq
  cases sel with
  | one p =>
    have eq : q = p := by simpa [Sel.places] using hq
    rw [eq]
    rcases selectionPlaced_one.mp placed with typed | ⟨_, word⟩
    · unfold RowEdit.addressTy at typed
      cases h : rt p.root with
      | none => simp [h] at typed
      | some _ => rfl
    · obtain ⟨z, _, u, rfl, _, typed⟩ := wordPos_iff.mp word
      unfold RowEdit.addressTy at typed
      show (rt z.root).isSome = true
      cases h : rt z.root with
      | none => simp [h] at typed
      | some _ => rfl
  | elems b es =>
    rw [selectionPlaced_elems] at placed
    simp only [RowEdit.selectionTyped, Bool.and_eq_true] at placed
    obtain ⟨storage, held⟩ := placed
    have base : (rt b.root).isSome = true := by
      cases hs : RowEdit.storageAt tc s rt b with
      | none => simp [hs] at storage
      | some u =>
        unfold RowEdit.storageAt RowEdit.addressTy at hs
        cases h : rt b.root with
        | none => simp [h] at hs
        | some _ => rfl
    simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
    have same : q.root = b.root := (congrArg Place.root (held.1 q hq)).trans rfl
    rw [same]
    exact base

/-- What the access that records a new binder wrote: the selection the event
formed, with the key sets the reference depends on. A selection outside every
frozen value is witnessed by any location of its source that is typed before
the event. -/
private theorem binding_recorded {pre : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {i : Nat} {ts : List Place} {support : RefSupport}
    (x : RowAccess d.toRowRun)
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (forms : d.formations pre e s prior) (records : d.sourceRecords)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : holder ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : holder.name ∈ e.boundRefs) (slot : e.boundRefs[i]? = some holder.name)
    (source : x.sourceAt pre e i holder.name ts support)
    (unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f) :
    ∃ (p : RPlace Ty) (sel : Sel), e.formedPlace d.context holder.name = some p ∧
      resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel ∧
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
        (d.captures pre).refs p = some sel ∧
      FirstEvent.Ready d.context (d.captures pre).input p ∧ .deref ∉ (writtenSteps d.context p).2 ∧
      holder.targets = resolve (d.captures pre).input p ∧
      recordSel ts support.base = some sel ∧
      x.after = x.before.setRoot (.binding d.f.act holder.name) (some (sel.capture support.selectors)) ∧
      (∀ q ∈ sel.places, q.root ≠ .binding d.f.act holder.name) ∧ SibsO (some sel) ∧
      x.after.root? (.binding d.f.act holder.name) = some (sel.capture support.selectors) ∧
      d.b.isRef holder.name = true ∧
      (sel.inFrozen = false → ∀ l ∈ resolve (d.captures pre).input p,
        TypedLocation d.context.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G l sel →
        RowSelection.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b holder
          ⟨sel.capture support.selectors, sel.places, l⟩) := by
  obtain ⟨post, events⟩ := after.1
  have split : d.node.evs = pre ++ e :: post := by simpa [List.append_assoc] using events.symm
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨p, sel, reads, t, place, capture, resolved, decl, layout, fresh⟩ := binding_formation forms bound
  obtain ⟨targets, ready, noDeref⟩ := binding_ready split member bound place
  unfold RowAccess.sourceAt at source
  obtain ⟨lower, index, record, s', sel', reads', snap, capture', pick', _⟩ := source
  have startStore : d.snapshot (d.captures pre).accesses = some s :=
    (d.position_of_boundary pre s prior before).2.2.2.1
  have eqs : s' = s := Option.some.inj (snap.symm.trans startStore)
  subst s'
  have eqSel : sel' = sel := congrArg (fun x : Store × Sel × List (Nat × Place) => x.2.1)
    (Option.some.inj (capture'.symm.trans capture))
  subst sel'
  have write : x.after = x.before.setRoot (.binding d.f.act holder.name)
      (some (sel.capture support.selectors)) :=
    recorded_write x.advance record pick'
  have stored : x.after.root? (.binding d.f.act holder.name) = some (sel.capture support.selectors) := by
    rw [write, Store.root?_setRoot_self]
  have within : i < e.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
  have lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length + 1 := by omega
  have hi : (RowEvent.accesses x.prior).length + 1 ≤ (d.captures (pre ++ [e])).accesses := by omega
  have kept := (binding_lookups split bound before after records).2.2
    ((RowEvent.accesses x.prior).length + 1) x.after lo hi x.snapshot_after
  have roots : ∀ q ∈ sel.places, q.root ≠ .binding d.f.act holder.name := by
    intro q hq eq
    have typed := selection_roots_typed (placed_of_source layout) q hq
    rw [eq, d.typesIn_of (r := .binding d.f.act holder.name) rfl, binding_untyped (d := d) he bound] at typed
    simp at typed
  refine ⟨p, sel, place, resolved, fresh, ready, noDeref, targets, pick', write, roots,
    placed_sibs (placed_of_source layout), stored, by simp [Body.isRef, decl], ?_⟩
  intro out l chosen witness
  rw [source_declared (fun _ => d.typesIn_of) out] at layout
  exact binding_finish before he place chosen (by rw [targets]; exact chosen) witness decl
    (binding_layout before he shared bound fresh out targets ready noDeref layout) kept stored unique

/-- The coherent witness immediately after the write of one item of a binding
event's batch, at the cut inside the batch where that item has been written
and the later binders have not [REF-1]. The access's record is the selection
the event formed, with the key sets the reference depends on. -/
theorem chosen_witness_at {pre : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {i : Nat} {ts : List Place} {support : RefSupport}
    (x : RowAccess d.toRowRun)
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (forms : d.formations pre e s prior) (records : d.sourceRecords)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    {tracks : Holder Ty → Loc Ty → Prop}
    (choices : Choices tracks d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G (d.captures pre).input)
    (direct : ∀ p, e.formedPlace d.context holder.name = some p → .content ∉ p.steps ∧ ∀ name, p.root ≠ .refParam name)
    (member : holder ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : holder.name ∈ e.boundRefs) (slot : e.boundRefs[i]? = some holder.name)
    (source : x.sourceAt pre e i holder.name ts support)
    (unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f) :
    ∃ (p : RPlace Ty) (sel : Sel) (l : Loc Ty), e.formedPlace d.context holder.name = some p ∧
      FromPath tracks d.context (d.captures pre).input p l ∧ recordSel ts support.base = some sel ∧ l ∈ holder.targets ∧
      x.after = x.before.setRoot (.binding d.f.act holder.name) (some (sel.capture support.selectors)) ∧
      (∀ q ∈ sel.places, q.root ≠ .binding d.f.act holder.name) ∧
      RowSelection.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b holder
        ⟨sel.capture support.selectors, sel.places, l⟩ := by
  have he : e ∈ d.node.evs := by
    obtain ⟨post, events⟩ := after.1
    rw [← events]
    simp
  obtain ⟨p, sel, place, resolved, fresh, ready, noDeref, targets, pick, write, roots, _, _, _, witnessed⟩ :=
    binding_recorded x before after forms records shared member bound slot source unique
  have out := chosen_binding_outside before he choices bound fresh ready noDeref (direct p place).1 (direct p place).2
  obtain ⟨l, chosen, origin, typed⟩ := chosen_binding_location before he choices bound resolved fresh out ready noDeref
  exact ⟨p, sel, l, place, origin, pick, by rw [targets]; exact chosen, write, roots, witnessed out l chosen typed⟩

/-- The coherent witness immediately after the write of one item of a binding
event's batch, at the cut inside the batch where that item has been written
and the later binders have not [REF-1]. The access's record is the selection
the event formed, with the key sets the reference depends on. -/
theorem binding_witness_at {pre : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    {G : TargetMap} {holder : Holder Ty} {i : Nat} {ts : List Place} {support : RefSupport}
    (x : RowAccess d.toRowRun)
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (forms : d.formations pre e s prior) (records : d.sourceRecords)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : holder ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : holder.name ∈ e.boundRefs) (slot : e.boundRefs[i]? = some holder.name)
    (source : x.sourceAt pre e i holder.name ts support)
    (unique : ∀ g ∈ d.st.frames, g.act = d.f.act → g = d.f) :
    ∃ sel : Sel, recordSel ts support.base = some sel ∧
      x.after = x.before.setRoot (.binding d.f.act holder.name) (some (sel.capture support.selectors)) ∧
      (∀ q ∈ sel.places, q.root ≠ .binding d.f.act holder.name) ∧ SibsO (some sel) ∧
      (HeldFrozen x.after d.f.act d.b holder ∨ ∃ l ∈ holder.targets,
        RowSelection.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b holder
          ⟨sel.capture support.selectors, sel.places, l⟩) := by
  have he : e ∈ d.node.evs := by
    obtain ⟨post, events⟩ := after.1
    rw [← events]
    simp
  obtain ⟨p, sel, _, resolved, fresh, ready, noDeref, targets, pick, write, roots, sibs, stored, ref, witnessed⟩ :=
    binding_recorded x before after forms records shared member bound slot source unique
  refine ⟨sel, pick, write, roots, sibs, ?_⟩
  cases out : sel.inFrozen with
  | true => exact .inl ⟨_, stored, (capture_frozen sel _).trans out, ref⟩
  | false =>
    obtain ⟨l, chosen, witness⟩ := binding_location before he shared bound resolved fresh out ready noDeref
    exact .inr ⟨l, by rw [targets]; exact chosen, witnessed out l chosen witness⟩

end Binding

/-- A new binding of an event is witnessed in the next store. -/
theorem rowBindingShares : RowBindingShares := by
  intro distinct C P Ty instCode instEq d pre e s s' prior later G
  intro val a before after _ forms shared h member _ bound
  exact binding_witness (d := d.toInput) before after forms d.toRowRun.source_records shared member bound
    (distinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running)

end RowBinding
end Kernel
