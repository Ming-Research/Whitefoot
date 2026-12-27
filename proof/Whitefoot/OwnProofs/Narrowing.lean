import Whitefoot.OwnProofs.ArgumentWords
import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.ExitExclusive
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowTailSelections
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.StructuralRow

/-!
# What a live activation may write only narrows

The `writes` entries of an activation's body select places from its entry
bindings and its argument temporaries. While the activation is on its stack,
no step of any strand widens that selection. A self-tail call can change the
entries without pushing a frame, so each argument temporary is followed from
its preparation, where the substituted row is checked, to the transfer that
installs it as an entry. Only references still present in the store can
contribute a selection.

The same holds of the structural entries alone (`Part`): the row check covers
each structural substituted entry with structural entries
(`structuralWritesCovered`).

`Within.row` is the step of a row and `partStep` that of a strand. The call
proof follows a whole call with them (`Aliasing.lean`), and the proofs of the
waiting frames one step (`Waiting.lean`, `Suspended.lean`).
-/

namespace Kernel
namespace CallScope

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The original call selects the places satisfying `chosen`. -/
def Under (chosen : Place → Prop) (q : Place) : Prop :=
  ∃ p, chosen p ∧ p.covers q = true

/-- The two bindings from which the entry can select, before and after
a transfer. Parameter positions matter even if the arguments are permuted. -/
def Slot (b : Body Ty) (e : RowEntry) (x : String) : Prop :=
  x = entryName e.path.param ∨
    ∃ i t, b.params[i]? = some (e.path.param, t, .ref) ∧ x = tempName "arg" i

def Within (chosen : Place → Prop) (b : Body Ty) (act : ActId) (s : Store) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ x, Slot b e x → ∀ h, s.root? (.binding act x) = some h →
    ∀ q ∈ ovPlaces (rowSels e.path.steps h.sel?), Under chosen q

/-- The entries read of a body `b`: those of its whole row or its structural
ones. -/
inductive Part (tc : TypeCells Ty) (b : Body Ty) : Body Ty → Prop
  | whole : Part tc b b
  | structural : Part tc b (b.structuralRow tc)

omit [DecidableEq Ty] in
theorem Part.params {tc : TypeCells Ty} {b part : Body Ty} (h : Part tc b part) : part.params = b.params := by
  cases h <;> rfl

omit [DecidableEq Ty] in
theorem Part.rows {tc : TypeCells Ty} {b part : Body Ty} (h : Part tc b part) {e : RowEntry}
    (he : e ∈ part.row) : e ∈ b.row := by
  cases h with
  | whole => exact he
  | structural => exact (List.mem_filter.mp he).1

private theorem sels_none (steps : List RowStep) : rowSels steps none = none := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem has_targets {steps : List RowStep} {h : Held} {q : Place}
    (hq : q ∈ ovPlaces (rowSels steps h.sel?)) : ∃ ts, h.targets = some ts := by
  cases h with
  | owned => simp [Held.sel?, sels_none, ovPlaces] at hq
  | ref | range => exact ⟨_, rfl⟩

variable {chosen : Place → Prop} {b : Body Ty} {act : ActId} {s : Store}

/-- What a path writes below a held reference, as its selection's places. -/
theorem held_places {path : RowPath} {h : Held} {q : Place} (hq : q ∈ ovPlaces (rowSels path.steps h.sel?)) :
    q ∈ heldRowPlaces path (some h) := by
  unfold heldRowPlaces
  rw [Option.bind_some]
  cases s : rowSels path.steps h.sel? with
  | none => rw [s] at hq; exact absurd hq ov_mem_none
  | some x => rw [s] at hq; exact hq

omit [DecidableEq Ty] in
theorem Within.entry (h : Within chosen b act s) {e : RowEntry} (he : e ∈ b.row) (hw : e.cat = .writes)
    {q : Place} (hq : q ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param)))) :
    Under chosen q := by
  cases hr : s.root? (.binding act (entryName e.path.param)) with
  | none => rw [hr, heldRowPlaces_none] at hq; cases hq
  | some held =>
    rw [hr] at hq
    exact h e he hw _ (.inl rfl) held hr q (FirstEvent.row_places hq)

/-! ## Preparing a self-tail argument -/

omit [DecidableEq Ty] in
/-- Resolution replaces only an initial dereference. Appending the row
steps therefore extends the resolved path or the suffix of its cover. -/
theorem resolve_subst {a : AState Ty} {p : RPlace Ty} {l : Loc Ty}
    (hl : l ∈ resolve a p) (path : RowPath) :
    l.extend (path.steps.map RowStep.toStepR) ∈ resolve a (path.subst p) := by
  obtain ⟨root, steps⟩ := p
  cases root <;> try (obtain rfl := List.mem_singleton.mp hl; exact List.mem_singleton_self _)
  case binding name =>
    cases steps with
    | nil =>
      obtain rfl := List.mem_singleton.mp hl
      cases hs : path.steps with
      | nil => simp [RowPath.subst, RPlace.extend, Loc.extend, hs, resolve]
      | cons step tail =>
        cases step <;> simp [RowPath.subst, RPlace.extend, Loc.extend, hs, RowStep.toStepR, resolve]
    | cons k rest =>
      cases k <;> try (obtain rfl := List.mem_singleton.mp hl; exact List.mem_singleton_self _)
      case deref =>
        simp only [resolve, RowPath.subst, RPlace.extend, List.cons_append] at hl ⊢
        split at hl
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
          exact List.mem_map.mpr ⟨u, hu, by cases u <;> simp [Loc.extend, RPlace.extend]⟩
        · obtain rfl := List.mem_singleton.mp hl
          exact List.mem_singleton_self _

variable {d : RowWhole C P Ty}

/-- A structural entry stays structural when a self-tail call substitutes the
argument its parameter's temporary was prepared from. -/
private theorem prepared_structural {e : RowEntry} (parts : d.b.structural d.R.tc e.path.place = true)
    {i : Nat} {t : Ty} (param : d.b.params[i]? = some (e.path.param, t, .ref)) {held : Held}
    (root : d.store.root? (.binding d.f.act (tempName "arg" i)) = some held)
    {sa : AState Ty} {args : List (Arg Ty)} (first : tailCallArgs d.context d.input d.node.evs = some (sa, args))
    (typed : argsTyped d.R.tc d.b d.b args 0 = true) {p : RPlace Ty} (arg : args[i]? = some (.ref p))
    {q : Place} (hq : q ∈ ovPlaces (rowSels e.path.steps held.sel?)) :
    d.b.structural d.R.tc (e.path.subst p) = true := by
  have held' := (stepLeaves_parts d.stepChecks.2).tailArgsHeld
  simp only [tailArgsHeld, first] at held'
  obtain ⟨w, sel, atTemp, formed, selects⟩ := RowTail.prepared_at held' arg
  obtain rfl := Option.some.inj (root.symm.trans atTemp)
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have distinct : d.b.boundNames.Nodup := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body))).1
  unfold argsTyped at typed
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp typed).2 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp arg).1)
  simp only [arg, Nat.add_zero, param, Bool.and_eq_true] at one
  obtain ⟨⟨_, layout⟩, agrees⟩ := one
  have places : q ∈ heldRowPlaces e.path (some held) := held_places hq
  cases type : d.b.placeTy d.R.tc p with
  | none => simp [type] at agrees
  | some u =>
    simp only [type] at agrees
    exact StructuralRow.substituted distinct (List.mem_of_getElem? param) layout type agrees
      (Held.sel?_of_selects selects) (concretize_of_resolveFormation formed) places parts

private theorem prepared {part : Body Ty} (of : Part d.R.tc d.b part)
    (old : ∀ r ∈ part.row, r.cat = .writes →
      ∀ y ∈ heldRowPlaces r.path (d.m.store.root? (.binding d.f.act (entryName r.path.param))), Under chosen y)
    {e : RowEntry} (he : e ∈ part.row) (hw : e.cat = .writes)
    {x : String} (slot : Slot part e x) {held : Held} {ts : List Place}
    (ht : held.targets = some ts) (root : d.store.root? (.binding d.f.act x) = some held)
    (record : transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
      d.node.evs (RowEvent.accesses d.events) (.binding d.f.act x) ts held.support = true)
    {q : Place} (hq : q ∈ ovPlaces (rowSels e.path.steps held.sel?)) : Under chosen q := by
  simp only [transferBindMatches, d.last_not_transfer, Bool.false_and, Bool.or_false, beq_self_eq_true,
    Bool.true_and] at record
  split at record <;> try contradiction
  rename_i sa args first
  obtain ⟨i, _, both⟩ := List.any_eq_true.mp record
  obtain ⟨name, loc⟩ := Bool.and_eq_true_iff.mp both
  have eq : x = tempName "arg" i := beq_iff_eq.mp name
  subst x
  obtain ⟨t, param⟩ : ∃ t, d.b.params[i]? = some (e.path.param, t, .ref) := by
    rcases slot with bad | ⟨j, t, hj, eq⟩
    · exact absurd bad.symm (entry_ne_argument _ _)
    · rw [ReleaseOwners.arg_inj eq, ← of.params]
      exact ⟨t, hj⟩
  cases arg : args[i]? with
  | none => simp [arg] at loc
  | some actual =>
    cases actual with
    | own => simp [arg] at loc
    | ref p =>
      simp only [arg] at loc
      obtain ⟨l, member, checks⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp loc).2
      obtain ⟨pre, fn, writes, dest, post, events, state⟩ := RowPrefixReferencesProof.first_tail first
      have mem : Ev.call fn args writes dest true ∈ d.node.evs := by simp [events]
      obtain ⟨_, _, _, typed, tails, rows, _⟩ := d.reached.1
      have self : fn = d.fn := by
        have check := (callsTyped_at typed d.body (List.mem_of_getElem? d.atNode) mem).1
        simp only [evTyped] at check
        split at check
        · simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2
        · contradiction
      subst fn
      rw [state] at member
      have tail := ReleaseOwners.check_at (R := d.R) _ tails d.body d.atNode d.state events
      have app := List.all_eq_true.mp tail (.ref p) (List.mem_of_getElem? arg)
      have fromEntry := List.all_eq_true.mp (Bool.and_eq_true_iff.mp app).1 l member
      have fromParam : ∃ y, l.known.root = .refParam y := by
        cases l with
        | path path | cover path _ _ _ => cases path with
          | mk r steps => cases r <;> simp [Loc.fromRefParam, Loc.known] at fromEntry ⊢
      have subst := substRow_mem (cb := d.b) (off := 0) arg param (of.rows he) rfl
      rw [hw] at subst
      have under : underRow d.R.tc d.context.proves part.row true
          (l.extend (e.path.steps.map RowStep.toStepR)) = true := by
        cases of with
        | whole =>
          have cover := ReleaseOwners.check_at (R := d.R) _
            (Bool.and_eq_true_iff.mp rows).2 d.body d.atNode d.state events
          have sub := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cover).1).2
          simp only [Ev.calledRow, d.body, Option.map_some] at sub
          exact List.all_eq_true.mp (List.all_eq_true.mp sub _ subst) _ (resolve_subst member e.path)
        | structural =>
          have parts := (Bool.and_eq_true_iff.mp rows).1
          unfold structuralWritesCovered at parts
          have cover := ReleaseOwners.check_at (R := d.R) _ parts d.body d.atNode d.state events
          have sub := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cover).1).2
          simp only [Ev.calledRow, d.body, Option.map_some] at sub
          have one := List.all_eq_true.mp sub _ subst
          have write : (RowCat.writes != .writes) = false := by decide
          have structural := prepared_structural (List.mem_filter.mp he).2 param root first
            (RowPrefixReferencesProof.tail_args_typed mem) arg hq
          simp only [write, structural, Bool.not_true, Bool.false_or] at one
          exact List.all_eq_true.mp one _ (resolve_subst member e.path)
      -- The judgment refuses a location that crosses a measure at a written parameter.
      have through : l.throughMeasure = false :=
        PassesArgs.noMeasure_at (.inl ⟨_, _, _, _, rfl, rfl, d.body⟩)
          (measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode
            (Realized.ins_of_stateAt d.body d.state) events)
          arg param (List.any_eq_true.mpr ⟨e, of.rows he, by simp [hw]⟩) member
      have conc := FirstEvent.extend_stored ht checks through hq
      have ext : (l.extend (e.path.steps.map RowStep.toStepR)).known.root = l.known.root := by
        cases l <;> rfl
      obtain ⟨r, hr, wr, er, y, hy, hyq⟩ := selectedEntry under conc (.inr (by rw [ext]; exact fromParam))
      rw [ext] at er
      rw [er, formationStore, Store.root?_setRoot_self] at hy
      obtain ⟨z, hz, hzy⟩ := old r hr wr y hy
      exact ⟨z, hz, ov_covers_trans hzy hyq⟩

/-! ## The row that installs a reference -/

/-- At an ordinary node a reference recorded for a reserved name was prepared
as a self-tail argument: a source binding and an atomic statement's binding
have source names. -/
private theorem reserved_record (d : RowWhole C P Ty) {x : String} {ts : List Place} {support : RefSupport}
    (reserved : machineName x = true)
    (bind : RowEvent.refBind (.binding d.f.act x) ts support ∈ d.events) :
    transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
      d.node.evs (RowEvent.accesses d.events) (.binding d.f.act x) ts support = true := by
  have recs := (stepLeaves_parts d.stepChecks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  rcases matchRefRecords_origin recs.2 bind with ⟨cap, hc, eq, _⟩ | other
  · have written := d.source_binding_written hc
    rw [← (Root.binding.inj eq).2, reserved] at written
    contradiction
  · rcases Bool.or_eq_true_iff.mp other with tr | atm
    · exact tr
    · obtain ⟨y, p, g, last, eq⟩ := atomicBindMatches_root atm
      obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
      have hy : machineName y = false := ReleaseOwners.event_names names (List.mem_of_getElem? d.body)
        _ (List.mem_of_getElem? d.atNode) _ (Ev.mem_of_getLast? last) y (by simp [Ev.names])
      rw [← (Root.binding.inj eq).2, reserved] at hy
      contradiction

/-- A place the next activation may write through a prepared argument lies
under one this activation may write through its own arguments. -/
theorem prepared_under (d : RowWhole C P Ty) {e : RowEntry} (he : e ∈ d.b.row) (hw : e.cat = .writes) {i : Nat}
    {t : Ty} (param : d.b.params[i]? = some (e.path.param, t, .ref)) {held : Held} {ts : List Place}
    (ht : held.targets = some ts) (root : d.store.root? (.binding d.f.act (tempName "arg" i)) = some held)
    (bind : RowEvent.refBind (.binding d.f.act (tempName "arg" i)) ts held.support ∈ d.events)
    {q : Place} (hq : q ∈ heldRowPlaces e.path (some held)) :
    ∃ r ∈ d.b.row, r.cat = .writes ∧
      ∃ y ∈ heldRowPlaces r.path (d.m.store.root? (.binding d.f.act (entryName r.path.param))),
        y.covers q = true := by
  have hq := FirstEvent.row_places hq
  obtain ⟨y, ⟨r, hr, wr, hy⟩, cover⟩ := prepared (d := d) (chosen := fun y => ∃ r ∈ d.b.row, r.cat = .writes ∧
      y ∈ heldRowPlaces r.path (d.m.store.root? (.binding d.f.act (entryName r.path.param)))) .whole
    (fun r hr wr y hy => ⟨y, ⟨r, hr, wr, hy⟩, ov_covers_refl y⟩) he hw (.inr ⟨i, t, param, rfl⟩) ht root
    (reserved_record d (Creation.argument_machine i) bind) hq
  exact ⟨r, hr, wr, y, hy, cover⟩

/-- An ordinary node prepares arguments and forms source references, so it
records no reference for an entry name. -/
theorem entry_kept (d : RowWhole C P Ty) (x : String) {ts : List Place} {support : RefSupport}
    (bind : RowEvent.refBind (.binding d.f.act (entryName x)) ts support ∈ d.events) : False := by
  have record := reserved_record d (Creation.entry_machine x) bind
  simp only [transferBindMatches, d.last_not_transfer, Bool.false_and, Bool.or_false, beq_self_eq_true,
    Bool.true_and] at record
  split at record <;> try contradiction
  obtain ⟨i, _, both⟩ := List.any_eq_true.mp record
  exact entry_ne_argument _ _ (beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).1)

private theorem ordinary (d : RowWhole C P Ty) {part : Body Ty} (of : Part d.R.tc d.b part)
    (old : Within chosen part d.f.act d.m.store) {e : RowEntry} (he : e ∈ part.row) (hw : e.cat = .writes)
    {x : String} (slot : Slot part e x) {held : Held} {ts : List Place}
    (ht : held.targets = some ts) (root : d.store.root? (.binding d.f.act x) = some held)
    (bind : RowEvent.refBind (.binding d.f.act x) ts held.support ∈ d.events)
    {q : Place} (hq : q ∈ ovPlaces (rowSels e.path.steps held.sel?)) : Under chosen q := by
  have reserved : machineName x = true := by
    rcases slot with rfl | ⟨i, _, _, rfl⟩
    · exact Creation.entry_machine _
    · exact Creation.argument_machine i
  exact prepared (d := d) of (fun _ hr wr _ hy => old.entry hr wr hy) he hw slot ht root
    (reserved_record d reserved bind) hq

omit [Code C P] in
private theorem transfer {R : SeqRun C P Ty} {fn : Nat} {t : Store} {c : Ctx Ty} {part : Body Ty}
    (of : Part R.tc b part) (old : Within chosen part act s) (hb : R.prog[fn]? = some b)
    (form : programFormed R.tc R.pr R.prog = true) (body : c.body = b)
    (entries : entryHeld c t act [.transfer fn b.params.length] = true)
    (copies : transferLeaves c s t act [.transfer fn b.params.length] = true)
    (empty : noPreparedRefs t act = true) : Within chosen part act t := by
  intro e he hw x slot h hr q hq
  rcases slot with rfl | ⟨i, _, _, rfl⟩
  · have rows : rowsOnRefParams R.prog = true := by
      unfold programFormed at form
      simp only [Bool.and_eq_true] at form
      exact form.2.1
    have par := List.all_eq_true.mp (List.all_eq_true.mp rows b (List.mem_of_getElem? hb)) e (of.rows he)
    obtain ⟨⟨y, ty, mode⟩, hmem, hx⟩ := List.any_eq_true.mp par
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [entryHeld, transferLeaves, List.getLast?_singleton, body] at entries copies
    have ent := List.all_eq_true.mp entries _ hmem
    have copy := List.all_eq_true.mp copies i (List.mem_range.mpr lt)
    cases hp : t.root? (.binding act e.path.param) with
    | none => simp [hp] at ent
    | some param =>
      simp [hp, hr] at ent
      cases ha : s.root? (.binding act (tempName "arg" i)) with
      | none => simp [hi, hp, ha] at copy
      | some arg =>
        simp [hi, hp, ha] at copy
        rw [← Held.sel?_of_sameRef ent, Held.sel?_of_sameRef copy] at hq
        exact old e he hw _ (.inr ⟨i, ty, by rw [of.params]; exact hi, rfl⟩) arg ha q hq
  · obtain ⟨ts, ht⟩ := has_targets hq
    have none := List.all_eq_true.mp empty _ (ov_root?_mem hr)
    simp [Creation.argument_name, ht] at none

variable {R : SeqRun C P Ty} {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
  {t : Store} {evs : List RowEvent} {ctl : Control P} {fn : Nat}

/-- A reference the store holds after a row was there before it, or the row
installed it in a binding of its own activation. -/
theorem row_reference {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) {r : Root} {held : Held} {ts : List Place}
    (hr : t.root? r = some held) (ht : held.targets = some ts) :
    m.store.root? r = some held ∨
      (∃ x, r = .binding f.act x) ∧ RowEvent.refBind r ts held.support ∈ evs := by
  obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨_, _, _, _, hx, hl⟩ := stepRealizes_ok hz
  have path : ∃ row, RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row t evs := by
    refine execRow_induction _ _ _ _ _ _ res (fun s acc => ∃ row,
      RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row s acc) ⟨_, .entry⟩ ?_
    exact fun path step _ _ => ⟨_, .step path step⟩
  obtain ⟨row, path⟩ := path
  have claims a value (mem : RowEvent.access a value ∈ evs) (hc : a.claim = true) :
      (value.bind Held.targets).isNone = true := by
    simp only [stepActs, Bool.and_eq_true] at hx
    have all := List.all_eq_true.mp hx.1.1.1 _ mem
    simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at all
    exact all.1
  rcases path.reference_origin claims hr ht with prior | bind
  · exact .inl prior
  refine .inr ⟨?_, bind⟩
  have recs := (stepLeaves_parts hl).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  rcases matchRefRecords_origin recs.2 bind with ⟨_, _, eq, _⟩ | other
  · exact ⟨_, eq⟩
  rcases Bool.or_eq_true_iff.mp other with tr | atm
  · cases r with
    | binding a x =>
      exact ⟨x, congrArg (Root.binding · x) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp tr).1)⟩
    | _ => exact absurd tr (by simp [transferBindMatches])
  · obtain ⟨x, _, _, _, eq⟩ := atomicBindMatches_root atm
    exact ⟨x, eq⟩

/-- A surviving reference at a different activation cannot have been
installed by this row. At this activation a transfer changes the whole
entry set together, and an ordinary node can only prepare arguments. -/
theorem Within.row {part : Body Ty} (of : Part R.tc b part) (old : Within chosen part act m.store) (hb : R.prog[fn]? = some b)
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m sid st f)
    (here : f.act = act → ∃ j, R.nodeOf f.point = some (fn, j))
    (res : R.result m st f = .ok t evs ctl) : Within chosen part act t := by
  obtain ⟨g, j, hn, hz⟩ := realizes_at reach.1 run
  have ok := res
  unfold Realized.result at ok
  rw [ok] at hz
  obtain ⟨c, input, node, hat, _, hl⟩ := stepRealizes_ok hz
  intro e he hw x slot h hr q hq
  obtain ⟨ts, ht⟩ := has_targets hq
  rcases row_reference reach run res hr ht with prior | ⟨⟨y, root⟩, bind⟩
  · exact old e he hw x slot h prior q hq
  have eq : f.act = act := (Root.binding.inj root).1.symm
  obtain ⟨k, point⟩ := here eq
  subst act
  rw [hn] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  obtain ⟨body, hbody, hi, hnd, rfl⟩ := nodeAt?_some hat
  rw [hb] at hbody
  obtain rfl := Option.some.inj hbody
  cases htr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
    exact ordinary (StepRow.whole
      { R := R, m := m, strand := sid, st := st, f := f, fn := g, j := j, b := b
        node := node, input := input, output := _, store := t, events := evs, ctl := ctl
        runs := reach.bare, running := run, point := hn, body := hb, atNode := hnd, ordinary := htr
        state := Realized.stateAt_of hb hi
        out := SeqRun.outAt_of (R := R) hb (pass.atNode lt).after
        result := res }) of old he hw slot ht hr bind hq
  | true =>
    have formed := nodeFormed_of_programFormed reach.1.2.1 hat
    have single := SelfTransfer.singleton reach.1.2.2.2.1 hb hnd formed htr
    have facts := stepLeaves_parts hl
    have ent := facts.entryHeld
    have copy := facts.transferLeaves
    have empty := facts.noPreparedRefs
    rw [single] at ent copy empty
    exact transfer (R := R) of old hb reach.1.2.1 rfl ent copy empty e he hw x slot h hr q hq

/-- The store changes of the machine controls install no reference, so one
held after them was there before. -/
theorem plain_reference {s t : Store} (steps : StackOrder.Plain s t) {a : ActId} {x : String} {held : Held}
    {ts : List Place} (hr : t.root? (.binding a x) = some held) (ht : held.targets = some ts) :
    s.root? (.binding a x) = some held := by
  induction steps with
  | refl => exact hr
  | put_plain _ put plain ih =>
    rcases reference_after_put put hr ht with prior | ⟨_, eq⟩
    · exact ih prior
    · rw [plain held eq] at ht
      contradiction
  | drop _ b ih =>
    by_cases eq : a = b
    · subst b
      rw [FrameStep.root?_drop_self] at hr
      contradiction
    · rw [FrameStep.root?_drop_other _ _ (fun _ he => eq (Root.binding.inj he).1)] at hr
      exact ih hr

omit [DecidableEq Ty] in
private theorem Within.plain (old : Within chosen b act s) (steps : StackOrder.Plain s t) :
    Within chosen b act t := by
  intro e he hw x slot h hr q hq
  obtain ⟨ts, ht⟩ := has_targets hq
  exact old e he hw x slot h (plain_reference steps hr ht) q hq

omit [DecidableEq Ty] in
theorem Within.bind (old : Within chosen b act s) {a : ActId} (ne : act ≠ a)
    (args : List (String × Held)) : Within chosen b act (bindArgs s a args) := by
  intro e he hw x slot h hr
  rw [(FrameStep.bindArgs_roots s a args).2 _ (fun _ he => ne (Root.binding.inj he).1)] at hr
  exact old e he hw x slot h hr

/-! ## The entry references of a waiting activation -/

/-- Each reference an entry binding of `a` holds in `t` was the one it held in
`s`. -/
def EntriesFrom (s t : Store) (a : ActId) : Prop :=
  ∀ x w ts, t.root? (.binding a (entryName x)) = some w → w.targets = some ts →
    s.root? (.binding a (entryName x)) = some w

theorem EntriesFrom.trans {s t u : Store} {a : ActId} (h : EntriesFrom s t a) (h' : EntriesFrom t u a) :
    EntriesFrom s u a :=
  fun x w ts hr ht => h x w ts (h' x w ts hr ht) ht

theorem EntriesFrom.plain {s t : Store} (steps : StackOrder.Plain s t) (a : ActId) : EntriesFrom s t a :=
  fun _ _ _ hr ht => plain_reference steps hr ht

theorem EntriesFrom.bind {s : Store} {a fresh : ActId} (ne : a ≠ fresh) (args : List (String × Held)) :
    EntriesFrom s (bindArgs s fresh args) a := by
  intro x w ts hr _
  rwa [(FrameStep.bindArgs_roots s fresh args).2 _ (fun _ he => ne (Root.binding.inj he).1)] at hr

/-- A row installs no reference in a binding of another activation. -/
theorem EntriesFrom.row {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) {a : ActId} (ne : a ≠ f.act) : EntriesFrom m.store t a := by
  intro x w ts hr ht
  rcases row_reference reach run res hr ht with prior | ⟨⟨_, eq⟩, _⟩
  · exact prior
  · exact (ne (Root.binding.inj eq).1).elim

/-- A row that calls installs no reference in an entry binding: only a
transfer writes those. -/
theorem EntriesFrom.calls {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m sid st f)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (res : R.result m st f = .ok t evs (.call entry args dests resume)) : EntriesFrom m.store t f.act := by
  intro x w ts hr ht
  rcases row_reference reach run res hr ht with prior | ⟨_, bind⟩
  · exact prior
  obtain ⟨g, j, hn, hz⟩ := realizes_at reach.1 run
  have ok := res
  unfold Realized.result at ok
  rw [ok] at hz
  obtain ⟨c, input, node, hat, hx, _⟩ := stepRealizes_ok hz
  obtain ⟨body, hb, hi, hnd, rfl⟩ := nodeAt?_some hat
  have ordinary : node.transfers = false := by
    cases htr : node.transfers with
    | false => rfl
    | true =>
      have formed := nodeFormed_of_programFormed reach.1.2.1 hat
      have single := SelfTransfer.singleton reach.1.2.2.2.1 hb hnd formed htr
      simp only [stepActs, Bool.and_eq_true] at hx
      have control := hx.2
      rw [single] at control
      unfold controlMatches at control
      generalize nodeReleases (ctxAt R.tc (R.pr g) body j) input [.transfer g body.params.length] = z at control
      obtain ⟨rels, ends⟩ := z
      simp at control
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
  exact (entry_kept (StepRow.whole
    { R := R, m := m, strand := sid, st := st, f := f, fn := g, j := j, b := body
      node := node, input := input, output := _, store := t, events := evs
      ctl := .call entry args dests resume
      runs := reach.bare, running := run, point := hn, body := hb, atNode := hnd, ordinary := ordinary
      state := Realized.stateAt_of hb hi
      out := SeqRun.outAt_of (R := R) hb (pass.atNode lt).after
      result := res }) x bind).elim

/-! ## The frame above the original caller -/

open Strands

/-- An activation of a strand at its depth in the stack. -/
structure Call where
  strand : StrandId
  depth : Nat
  act : ActId
  fn : Nat

variable {w : Call} {nodes : P → Option (Nat × Nat)} {xs : List (Strand P)}
  {fs gs : List (Frame P)} {x y : Strand P}

def Away (w : Call) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, f.act ≠ w.act

def Marked (w : Call) (nodes : P → Option (Nat × Nat)) (fs : List (Frame P)) : Prop :=
  ∃ above g below, fs = above ++ g :: below ∧ below.length = w.depth ∧ Away w above ∧ Away w below ∧
    g.act = w.act ∧ ∃ j, nodes g.point = some (w.fn, j)

def Located (w : Call) (nodes : P → Option (Nat × Nat)) (xs : List (Strand P)) : Prop :=
  (∃ x, strandAt xs w.strand = some x ∧ Marked w nodes x.frames) ∧
  ∀ y ∈ xs, y.id ≠ w.strand → Away w y.frames

/-- A stack that still has the frame: it is above the depth, or the
activation is in it. -/
def Kept (w : Call) (fs : List (Frame P)) : Prop :=
  w.depth < fs.length ∨ ∃ g ∈ fs, g.act = w.act

def Deep (w : Call) (xs : List (Strand P)) : Prop :=
  ∀ y, strandAt xs w.strand = some y → Kept w y.frames

private theorem Located.top (loc : Located w nodes xs) (hs : strandAt xs sid = some st)
    (fr : st.frames = f :: fs) (eq : f.act = w.act) : ∃ j, nodes f.point = some (w.fn, j) := by
  obtain ⟨mem, id⟩ := strandAt_some hs
  have same : sid = w.strand := by
    apply Classical.byContradiction
    intro ne
    exact loc.2 st mem (by rwa [id]) f (by rw [fr]; exact List.mem_cons_self) eq
  obtain ⟨x, hx, above, g, below, shape, _, away, _, _, point⟩ := loc.1
  rw [same, hx] at hs
  cases Option.some.inj hs
  rw [fr] at shape
  cases above with
  | nil => cases shape; exact point
  | cons a l =>
    cases shape
    exact (away _ List.mem_cons_self eq).elim

theorem Located.allocated (loc : Located w R.nodeOf m.strands) {K : Machine P → Prop} (reach : R.ReachedWith K m) :
    FrameStep.Allocated m w.act := by
  obtain ⟨x, hx, above, g, below, shape, _, _, _, eq, _⟩ := loc.1
  have mem : g ∈ x.frames := by simp [shape]
  rw [← eq]
  exact reach.2.2.1.allocated (strandAt_some hx).1 mem

/-- How a control can change a stack. A pushed frame has a fresh
activation. The depth bound below will rule out popping the marked frame. -/
private inductive Move (w : Call) (nodes : P → Option (Nat × Nat)) :
    List (Frame P) → List (Frame P) → Prop where
  | same {fs : List (Frame P)} : Move w nodes fs fs
  | top {f g : Frame P} {rest : List (Frame P)} (act : g.act = f.act)
      (point : ∀ n j, nodes f.point = some (n, j) → ∃ k, nodes g.point = some (n, k)) :
      Move w nodes (f :: rest) (g :: rest)
  | push {fs gs : List (Frame P)} {g : Frame P} (prev : Move w nodes fs gs) (size : gs.length = fs.length)
      (fresh : g.act ≠ w.act) : Move w nodes fs (g :: gs)
  | pop {f : Frame P} {rest : List (Frame P)} : Move w nodes (f :: rest) rest

private theorem Move.away (move : Move w nodes fs gs) (old : Away w fs) : Away w gs := by
  induction move with
  | same => exact old
  | top act _ =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [act]
      exact old _ List.mem_cons_self
    · exact old z (List.mem_cons_of_mem _ hz)
  | push _ _ fresh ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fresh
    · exact ih old z hz
  | pop => exact fun z hz => old z (List.mem_cons_of_mem _ hz)

private theorem Move.marked (move : Move w nodes fs gs) (old : Marked w nodes fs)
    (deep : Kept w gs) : Marked w nodes gs := by
  induction move with
  | same => exact old
  | @top f g rest act point =>
    obtain ⟨above, a, below, shape, len, away, older, eq, j, hj⟩ := old
    cases above with
    | nil =>
      cases shape
      exact ⟨[], g, rest, rfl, len, away, older, act.trans eq, point _ _ hj⟩
    | cons a' tail =>
      cases shape
      refine ⟨g :: tail, a, below, rfl, len, ?_, older, eq, j, hj⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [act]
        exact away _ List.mem_cons_self
      · exact away z (List.mem_cons_of_mem _ hz)
  | @push fs gs g prev size fresh ih =>
    have kept : Kept w gs := by
      obtain ⟨above, a, below, shape, len, _⟩ := old
      left
      rw [size, shape, List.length_append, List.length_cons, len]
      omega
    obtain ⟨above, a, below, shape, len, away, older, eq, here⟩ := ih old kept
    refine ⟨g :: above, a, below, by simp [shape], len, ?_, older, eq, here⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fresh
    · exact away z hz
  | pop =>
    obtain ⟨above, a, below, shape, len, away, older, eq, here⟩ := old
    cases above with
    | nil =>
      cases shape
      rcases deep with lt | ⟨z, hz, same⟩
      · omega
      · exact (older z hz same).elim
    | cons _ tail =>
      cases shape
      exact ⟨tail, a, below, rfl, len, fun z hz => away z (List.mem_cons_of_mem _ hz), older, eq, here⟩

private theorem Located.set (loc : Located w nodes xs) (hs : strandAt xs sid = some x)
    (id : y.id = x.id) (move : Move w nodes x.frames y.frames)
    (deep : Deep w (setL xs y)) : Located w nodes (setL xs y) := by
  obtain ⟨⟨z, hz, mark⟩, other⟩ := loc
  constructor
  · by_cases same : z.id = y.id
    · have new := strandAt_setL_self hz same
      have eq : w.strand = sid := (strandAt_some hz).2.symm.trans
        (same.trans (id.trans (strandAt_some hs).2))
      rw [← eq, hz] at hs
      cases Option.some.inj hs
      exact ⟨y, new, move.marked mark (deep y new)⟩
    · exact ⟨z, strandAt_setL_other hz same, mark⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    split
    · intro ne
      exact move.away (other x (strandAt_some hs).1 (by rwa [← id]))
    · exact other v hv

private theorem Located.append (loc : Located w nodes xs) (away : Away w y.frames) :
    Located w nodes (xs ++ [y]) := by
  obtain ⟨⟨z, hz, mark⟩, other⟩ := loc
  refine ⟨⟨z, FrameStep.find?_append_some hz, mark⟩, ?_⟩
  intro u hu ne
  rcases List.mem_append.mp hu with hu | hu
  · exact other u hu ne
  · cases List.mem_singleton.mp hu
    exact away

private theorem nextPoint {p q : P} {n j : Nat}
    (here : nodes p = some (n, j)) (next : ∃ k, nodes q = some (n, k)) :
    ∀ n' j', nodes p = some (n', j') → ∃ k, nodes q = some (n', k) := by
  intro n' j' h
  rw [here] at h
  cases h
  exact next

/-! ## The control after the row -/

variable {u : Machine P} {effects : List Effect}

omit [DecidableEq Ty] in
/-- Repointing includes a self transfer. A join and an atomic begin
keep their point until the corresponding waiting step finishes. -/
private theorem control {g j : Nat} {node : Node Ty} {env : Env} {accs : List Access}
    {eff : List Effect} (old : Within chosen b w.act m.store)
    (loc : Located w nodes m.strands) (numbered : FrameStep.Allocated m w.act)
    (hs : strandAt m.strands sid = some st) (fr : st.frames = f :: fs)
    (id : x.id = st.id) (xf : x.frames = st.frames)
    (point : nodes f.point = some (g, j)) (stays : ControlStays nodes g node ctl)
    (vals : HostCalls.supplied env m f.origin ctl)
    (hc : applyControl env m x f fs ctl accs eff = .next u effects) (deep : Deep w u.strands) :
    Within chosen b w.act u.store ∧ Located w nodes u.strands := by
  have replace (y : Strand P) (shape : u.strands = setL m.strands y) (hid : y.id = st.id)
      (move : Move w nodes (f :: fs) y.frames) : Located w nodes u.strands := by
    rw [shape] at deep ⊢
    exact loc.set hs hid (by rw [fr]; exact move) deep
  cases ctl
  case goto n =>
    refine ⟨?_, replace _ (goto_strands hc) id (.top rfl (nextPoint point stays))⟩
    simp only [applyControl] at hc
    cases hc
    exact old
  case scopeExit ends rel n =>
    obtain ⟨ps, h⟩ := scopeExit_strands hc
    refine ⟨?_, replace _ h id (.top rfl (nextPoint point stays))⟩
    simp only [applyControl] at hc
    split at hc
    · cases hc
      simp only [Machine.setStrand]
      split
      · exact old
      · simpa only [Machine.emit_store] using old
    · cases hc
  case call entry args dests resume =>
    have fresh : (f.origin, (m.counts f.origin).acts) ≠ w.act := by
      intro eq
      rw [← eq] at numbered
      exact Nat.lt_irrefl _ numbered.1
    refine ⟨?_, replace _ (call_strands hc) id
      (.push (.top rfl (nextPoint point stays.2)) rfl fresh)⟩
    simp only [applyControl] at hc
    cases hc
    simp only [Machine.setStrand, Machine.setCounts, Machine.emit_store]
    exact old.bind fresh.symm args
  case ret r =>
    refine ⟨old.plain (StackOrder.ret_store .refl hc), ?_⟩
    rcases ret_strands hc with h | ⟨eq, _, _, h⟩ | ⟨eq, _, _, h⟩ | ⟨_, _, _, h⟩
    · rw [h]; exact loc
    · subst fs; exact replace _ h id .pop
    · subst fs; exact replace _ h id .pop
    · subst fs; exact replace _ h id .pop
  case create kind walk value dest n =>
    cases kind <;> try contradiction
    refine ⟨?_, replace _ (ctlCreate_strands hc) id (.top rfl (nextPoint point stays))⟩
    simp only [applyControl] at hc
    split at hc
    · rename_i mc he
      cases hc
      change Within chosen b w.act mc.store
      refine old.plain (.put_plain ?_ (create_ok_store he) (fun _ e => by cases e; rfl))
      exact .put_plain .refl (Store.put_root _ _ _) (fun _ e => by cases e; rfl)
    · cases hc
  case start entry args dest n walk =>
    obtain ⟨z, hz, zid, start, _⟩ := start_strands hc
    have fresh : (f.origin ++ [(m.counts f.origin).started], 0) ≠ w.act := by
      intro eq
      have reserved := numbered.2
      rw [← eq] at reserved
      exact Nat.lt_irrefl _ (reserved _ _ (List.prefix_refl _))
    constructor
    · simp only [applyControl] at hc
      cases hc
      simp only [Machine.setStrand, Machine.emit_store, Machine.setCounts]
      exact old.bind fresh.symm args
    · have away : Away w z.frames := by
        intro a ha
        rw [start] at ha
        cases List.mem_singleton.mp ha
        intro same
        exact fresh (by rw [← zid]; exact same)
      rw [hz] at deep ⊢
      refine (loc.append away).set (sid := sid) (FrameStep.find?_append_some hs) id ?_ deep
      rw [fr]
      exact .top rfl (nextPoint point stays)
  case join n =>
    refine ⟨?_, replace _ (join_strands hc) id (.top rfl (fun _ j h => ⟨j, h⟩))⟩
    simp only [applyControl] at hc
    cases hc
    exact old
  case joinOne dest n =>
    obtain ⟨_, _, _, _, _, h⟩ := joinOne_strands hc
    refine ⟨?_, replace _ h id (.top rfl (fun _ j h => ⟨j, h⟩))⟩
    simp only [applyControl] at hc
    split at hc <;> cases hc
    exact old
  case share o dest n =>
    refine ⟨?_, replace _ (ctlShare_strands hc) id (.top rfl (nextPoint point stays))⟩
    simp only [applyControl] at hc
    split at hc
    · rename_i mc he
      cases hc
      exact old.plain (StackOrder.Plain.share (u := mc) .refl he)
    · cases hc
  case atomicBegin o hd n =>
    refine ⟨?_, replace _ (ctlAtomicBegin_strands hc).2 id ?_⟩
    · simp only [applyControl] at hc
      split at hc
      · cases hc
      · split at hc
        · rename_i _ he
          cases hc
          simp only [Machine.setStrand, StackOrder.begins_store he]
          exact old
        · cases hc
    · change Move w nodes (f :: fs) x.frames
      rw [xf, fr]
      exact .same
  case atomicEnd n =>
    obtain ⟨_, h⟩ := ctlAtomicEnd_strands hc
    refine ⟨?_, replace _ h id (.top rfl (nextPoint point stays))⟩
    simp only [applyControl] at hc
    split at hc
    · rename_i _ _ he
      cases hc
      simp only [Machine.setStrand, StackOrder.complete_store _ he]
      exact old
    · cases hc
  case input dest n =>
    exact ⟨old.plain (StackOrder.Plain.input .refl vals hc),
      replace _ (ctlInput_strands hc) id (.top rfl (nextPoint point stays))⟩
  case host name args waits dest writes n =>
    obtain ⟨_, h, _⟩ := ctlHost_strands hc
    exact ⟨old.plain (StackOrder.Plain.host .refl vals hc),
      replace _ h id (.top rfl (nextPoint point stays))⟩
  case endExecution =>
    rw [StackOrder.end_store hc, ctlEnd_strands hc]
    exact ⟨old, loc⟩
  all_goals contradiction

/-! ## Following the call through the execution -/

def Live (w : Call) (R : SeqRun C P Ty) (chosen : Place → Prop) (b : Body Ty)
    (m : Machine P) : Prop :=
  Within chosen b w.act m.store ∧ Located w R.nodeOf m.strands

/-- What the entries of the callee's row, or its structural ones, select stays
under the places `chosen` over a step of any strand. -/
theorem partStep {part : Body Ty} (of : Part R.tc b part) (h : R.Reached m) (live : Live w R chosen part m)
    (hb : R.prog[w.fn]? = some b) (hu : stepStrand R.code R.env m sid = .next u effects)
    (deep : Deep w u.strands) : Live w R chosen part u := by
  obtain ⟨old, loc⟩ := live
  have shape := reached_strands h.1 h.2.2.1
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape hu
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have change (y : Strand P) (strands : u.strands = setL m.strands y) (id : y.id = st.id)
      (move : Move w R.nodeOf st.frames y.frames) : Located w R.nodeOf u.strands := by
    rw [strands] at deep ⊢
    exact loc.set hs id move deep
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at hu
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        refine ⟨old.plain (StackOrder.Plain.release (u := m₃) .refl hr), ?_⟩
        rw [setStrand_strands, release_strands hr] at deep ⊢
        exact loc.set hs rfl .same deep
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        refine ⟨old.plain (StackOrder.life_plain (u := m₃) h hr), ?_⟩
        rw [setStrand_strands, endOfLife_strands hr] at deep ⊢
        exact loc.set hs rfl .same deep
    | drop a =>
      simp only [pendingStep] at hu
      split at hu
      · cases hu
      · cases hu
        constructor
        · simp only [Machine.setStrand, Machine.dropActivation_store, Machine.emit_store]
          exact old.plain (.drop .refl a)
        · rw [setStrand_strands, Machine.dropActivation_strands, Machine.emit_strands] at deep ⊢
          exact loc.set hs rfl .same deep
  | nil =>
    rcases (shape.2.2 st mem).mode with hmode | ⟨g, rest, ids, next, hfr, hmode, wait⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, wait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hc hex hp hmode] at hu
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hu
      rw [hreach] at hu
      cases hfr : st.frames with
      | nil => simp [hfr] at hu
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at hu
        | ok t evs ctl =>
          have run : R.Running m sid st f := ⟨⟨h.2.2.1, h.2.2.1.busy_row res, h.2.2.1.calm hex⟩, hend, hs, hp, hmode, callers, hfr⟩
          have post := old.row of hb h run (loc.top hs hfr) res
          obtain ⟨fn, j, point, hrz⟩ := realizes_at h.1 run
          rw [res] at hrz
          obtain ⟨cx, st0, node, hat, hacts, _⟩ := stepRealizes_ok hrz
          obtain ⟨body, hbody, _, hnd, rfl⟩ := nodeAt?_some hat
          simp only [stepActs, Bool.and_eq_true] at hacts
          have typed : ∀ f' k, node.evs.getLast? = some (.transfer f' k) → f' = fn := by
            intro f' k hl
            have hty := (callsTyped_at h.1.2.2.2.1 hbody (List.mem_of_getElem? hnd)
              (Ev.mem_of_getLast? hl)).1
            simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at hty
            exact hty.1
          have stays := controlMatches_stays hnd typed hacts.2
          simp only [hfr, res] at hu
          obtain ⟨M, accs, eff, hMs, hMc, hMt, applyCtl⟩ : ∃ (M : Machine P)
              (accs : List Access) (eff : List Effect), M.strands = m.strands ∧
              (∀ o, M.counts o = m.counts o) ∧ M.store = t ∧
              applyControl R.env M { st with frames := f :: callers, steps := st.steps + 1 }
                f callers ctl accs eff = .next u effects :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hu⟩
          exact control (w := w) (b := part) (chosen := chosen) (sid := sid) (st := st)
            (m := M) (x := { st with frames := f :: callers, steps := st.steps + 1 })
            (by rw [hMt]; exact post) (by rw [hMs]; exact loc) (by
              have old := loc.allocated h
              exact ⟨by rw [hMc]; exact old.1,
                FrameStep.reservedGrow old.2 fun o => Nat.le_of_eq (by rw [hMc])⟩)
            (by rw [hMs]; exact hs) hfr rfl hfr.symm point stays
            (HostCalls.supplied_counts (funext hMc) (HostCalls.supplied_at h.1 run hc res)) applyCtl deep
    · obtain ⟨_, _, _, _, point, _, _, ⟨k, nextAt, _⟩, _⟩ := wait
      obtain ⟨st', h2, id, _, _, _, _, _, _, _, hfr'⟩ :=
        joining_strands hend hs hc hex hp hmode hfr hu
      refine ⟨old.plain (StackOrder.joining_store hend hs hc hex hp hmode .refl
        (StackOrder.result_plain h) hu), change st' h2 id ?_⟩
      rw [hfr, hfr']
      exact .top rfl (nextPoint point ⟨k, nextAt⟩)
    · obtain ⟨_, _, _, _, point, _, _, ⟨k, nextAt, _⟩, _⟩ := wait
      obtain ⟨st', h2, id, _, _, _, _, _, hcase⟩ := atomic_strands hend hs hc hex hp hmode hfr
        ((reached_strands h.1 h.2.2.1).held_alone hs hmode) hu
      refine ⟨by rw [StackOrder.atomic_store hend hs hc hex hp hmode hu]; exact old, change st' h2 id ?_⟩
      rcases hcase with ⟨_, same, _⟩ | ⟨_, _, moved⟩
      · rw [same]; exact .same
      · rw [hfr, moved]; exact .top rfl (nextPoint point ⟨k, nextAt⟩)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting h.1 h.2.2.1 mem hmode
      exact ⟨old.plain (StackOrder.Plain.resume .refl hend hs hc hex hp hmode vals given hu),
        change _ (resumed_strands hend hs hc hex hp hfr hmode hu) rfl .same⟩

/-- The host's production writes values and leaves every frame where it is. -/
theorem hostStep (h : R.Reached m) (live : Live w R chosen b m)
    (step : stepAt R.code R.env m (.host sid) = some u) (deep : Deep w u.strands) : Live w R chosen b u := by
  obtain ⟨_, _, _, _, _, _, hs, _, _, _, _, same⟩ := HostCalls.produced_strands step
  refine ⟨live.1.plain (StackOrder.Plain.production .refl step fun x k d ws n hx mode =>
    (HostCalls.supplied_waiting h.1 h.2.2.1 (List.mem_of_find?_eq_some hx) mode).1), ?_⟩
  rw [same] at deep ⊢
  exact live.2.set hs rfl .same deep

theorem strandStep (h : R.Reached m) (live : Live w R chosen b m)
    (hb : R.prog[w.fn]? = some b) (hu : stepStrand R.code R.env m sid = .next u effects)
    (deep : Deep w u.strands) : Live w R chosen b u := partStep .whole h live hb hu deep

omit [DecidableEq Ty] in
theorem shiftStep (here : R.At m) (live : Live w R chosen b m) (sh : R.Shift m sid u) (deep : Deep w u.strands) :
    Live w R chosen b u := by
  have strands := sh.strands
  rw [setStrand_strands] at strands
  refine ⟨fun e he writes x slot h root => ?_, ?_⟩
  · obtain ⟨y, hy, above, g, below, shape, _, _, _, eq, _⟩ := live.2.1
    refine live.1 e he writes x slot h ?_
    rw [← root, ← eq]
    exact (sh.bindings here (strandAt_some hy).1 (by rw [shape]; simp) x).symm
  · unfold Deep at deep
    rw [strands] at deep ⊢
    refine live.2.set sh.found (y := SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) rfl ?_ deep
    show Move w R.nodeOf sh.st.frames ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest)
    rw [sh.frames]
    exact .top rfl fun n j point => ⟨j, sh.node.trans point⟩

end CallScope
end Kernel
