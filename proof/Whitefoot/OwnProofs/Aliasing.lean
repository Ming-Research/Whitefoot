import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.StackOrder

/-!
# Part L4, block F, part 4 (#1147). The writes of a live call

The places selected by the original call stay fixed. A self-tail call
can change the entries without pushing a frame. Follow each argument
temporary from its preparation, where the substituted row is checked,
to the transfer that installs it as an entry. Only references still
present in the store can contribute a selection.
-/

namespace Kernel
namespace CallScope

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The original call selects the places satisfying `chosen`. -/
private def Under (chosen : Place → Prop) (q : Place) : Prop :=
  ∃ p, chosen p ∧ p.covers q = true

/-- The two bindings from which the entry can select, before and after
a transfer. Parameter positions matter even if the arguments are permuted. -/
private def Slot (b : Body Ty) (e : RowEntry) (x : String) : Prop :=
  x = entryName e.path.param ∨
    ∃ i t, b.params[i]? = some (e.path.param, t, .ref) ∧ x = tempName "arg" i

private def Within (chosen : Place → Prop) (b : Body Ty) (act : ActId) (s : Store) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ x, Slot b e x → ∀ h, s.root? (.binding act x) = some h →
    ∀ q ∈ ovPlaces (rowSels e.path.steps h.sel?), Under chosen q

private theorem sels_none (steps : List RowStep) : rowSels steps none = none := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem has_targets {steps : List RowStep} {h : Held} {q : Place}
    (hq : q ∈ ovPlaces (rowSels steps h.sel?)) : ∃ ts, h.targets = some ts := by
  cases h with
  | owned => simp [Held.sel?, sels_none, ovPlaces] at hq
  | ref | range => exact ⟨_, rfl⟩

variable {chosen : Place → Prop} {b : Body Ty} {act : ActId} {s : Store}

private theorem Within.entry (h : Within chosen b act s) (tc : TypeCells Ty) (v : Valuation)
    {e : RowEntry} (he : e ∈ b.row) (hw : e.cat = .writes)
    {q : Place} (hq : q ∈ selPlaces tc v s act e.path.place) : Under chosen q := by
  rw [ov_selPlaces, concretize_entry] at hq
  cases hr : s.root? (.binding act (entryName e.path.param)) with
  | none => simp [hr, sels_none, ovPlaces] at hq
  | some held =>
    rw [hr, Option.bind_some] at hq
    exact h e he hw _ (.inl rfl) held hr q hq

/-! ## Preparing a self-tail argument -/

/-- Resolution replaces only an initial dereference. Appending the row
steps therefore extends the resolved path or the suffix of its cover. -/
private theorem resolve_subst {a : AState Ty} {p : RPlace Ty} {l : Loc Ty}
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
        · rename_i holder hh
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
          rw [hh]
          exact List.mem_map.mpr ⟨u, hu, by cases u <;> simp [Loc.extend, RPlace.extend]⟩
        · rename_i hh
          obtain rfl := List.mem_singleton.mp hl
          rw [hh]
          exact List.mem_singleton_self _

/-- A captured prefix suffices for an exact path. For a cover the anchor
stays fixed and the row steps can only descend from a captured target. -/
private theorem extend_selection {tc : TypeCells Ty} {v : Valuation} {l : Loc Ty} {held : Held}
    {ts : List Place} {steps : List RowStep} {q : Place} (ht : held.targets = some ts)
    (hl : locHolds tc v s act l ts held.base = true)
    (hq : q ∈ ovPlaces (rowSels steps held.sel?)) :
    concretizesB tc v s act (l.extend (steps.map RowStep.toStepR)) q = true := by
  rw [← fold_rowSteps (tc := tc) (val := v) (st := s)] at hq
  cases l with
  | path p =>
    obtain ⟨x, walk, hx, hc, hp⟩ := FirstEvent.exact_selection ht hl
    rw [hx] at hq
    cases hy : (steps.map RowStep.toStepR).foldl (ovStep tc v s) (some x) with
    | none => rw [hy] at hq; exact absurd hq ov_mem_none
    | some y =>
      rw [hy] at hq
      obtain ⟨z, hz, pre⟩ := FirstEvent.extend_prefix _ hp hy
      apply List.contains_iff_mem.mpr
      change q ∈ selPlaces tc v s act (p.extend (steps.map RowStep.toStepR))
      rw [ov_selPlaces]
      unfold RPlace.extend
      rw [ov_conc_append, hc, hz]
      exact pre.places_subset hq
  | cover anchor tag suf =>
    have nd : ∀ k ∈ steps.map (RowStep.toStepR (Ty := Ty)), k ≠ .deref := by
      intro k hk
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
      cases r <;> simp [RowStep.toStepR]
    obtain ⟨y, hy, hyq⟩ := ov_fold_covers_nd _ nd _ q hq
    have hs : ovPlaces held.sel? = ts := by cases held <;> cases ht <;> rfl
    rw [hs] at hy
    have hm := locHolds_concretizesB hl y hy
    simp only [Loc.extend, concretizesB, List.any_eq_true] at hm ⊢
    obtain ⟨z, hz, hzy⟩ := hm
    exact ⟨z, hz, ov_covers_trans hzy hyq⟩

variable {d : RowRun C P Ty}

private theorem prepared (old : Within chosen d.b d.f.act d.m.store)
    {e : RowEntry} (he : e ∈ d.b.row) (hw : e.cat = .writes)
    {x : String} (slot : Slot d.b e x) {held : Held} {ts : List Place}
    (ht : held.targets = some ts)
    (record : transferBindMatches d.context (d.R.val d.m d.f) d.m.store d.store d.f.act d.input
      d.node.evs (RowEvent.accesses d.events) (.binding d.f.act x) ts held.base = true)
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
    · rw [ReleaseOwners.arg_inj eq]
      exact ⟨t, hj⟩
  cases arg : args[i]? with
  | none => simp [arg] at loc
  | some actual =>
    cases actual with
    | own => simp [arg] at loc
    | ref p =>
      simp only [arg] at loc
      obtain ⟨l, member, checks⟩ := List.any_eq_true.mp loc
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
      have fromEntry := List.all_eq_true.mp app l member
      have root : ∃ y, l.known.root = .refParam y := by
        cases l with
        | path path | cover path _ _ => cases path with
          | mk r steps => cases r <;> simp [Loc.fromRefParam, Loc.known] at fromEntry ⊢
      have cover := ReleaseOwners.check_at (R := d.R) _ rows d.body d.atNode d.state events
      have sub := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cover).1).2
      simp only [Ev.calledRow, d.body, Option.map_some] at sub
      have subst := substRow_mem (cb := d.b) (off := 0) arg param he rfl
      rw [hw] at subst
      have under := List.all_eq_true.mp (List.all_eq_true.mp sub _ subst) _ (resolve_subst member e.path)
      have conc := extend_selection ht (Bool.and_eq_true_iff.mp checks).2 hq
      have ext : (l.extend (e.path.steps.map RowStep.toStepR)).known.root = l.known.root := by
        cases l <;> rfl
      obtain ⟨r, hr, wr, er, y, hy, hyq⟩ := selectedEntry under conc (.inr (by rw [ext]; exact root))
      rw [ext] at er
      rw [er, ov_selPlaces, concretize_entry, formationStore, Store.root?_setRoot_self] at hy
      obtain ⟨z, hz, hzy⟩ := old.entry d.R.tc (d.R.val d.m d.f) hr wr (q := y)
        (by rw [ov_selPlaces, concretize_entry]; exact hy)
      exact ⟨z, hz, ov_covers_trans hzy hyq⟩

/-! ## The row that installs a reference -/

private theorem ordinary (d : RowRun C P Ty) (old : Within chosen d.b d.f.act d.m.store)
    {e : RowEntry} (he : e ∈ d.b.row) (hw : e.cat = .writes)
    {x : String} (slot : Slot d.b e x) {held : Held} {ts : List Place}
    (ht : held.targets = some ts)
    (bind : RowEvent.refBind (.binding d.f.act x) ts held.base ∈ d.events)
    {q : Place} (hq : q ∈ ovPlaces (rowSels e.path.steps held.sel?)) : Under chosen q := by
  have reserved : machineName x = true := by
    rcases slot with rfl | ⟨i, _, _, rfl⟩
    · exact Creation.entry_machine _
    · exact Creation.argument_machine i
  have recs := (stepLeaves_parts d.stepChecks.2).1
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  rcases matchRefRecords_origin recs.2 bind with ⟨cap, hc, eq, _⟩ | other
  · have written := d.source_binding_written hc
    rw [← (Root.binding.inj eq).2, reserved] at written
    contradiction
  · rcases Bool.or_eq_true_iff.mp other with tr | atm
    · exact prepared (d := d) old he hw slot ht tr hq
    · obtain ⟨y, p, g, last, eq⟩ := atomicBindMatches_root atm
      obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
      have hy : machineName y = false := ReleaseOwners.event_names names (List.mem_of_getElem? d.body)
        _ (List.mem_of_getElem? d.atNode) _ (Ev.mem_of_getLast? last) y (by simp [Ev.names])
      rw [← (Root.binding.inj eq).2, reserved] at hy
      contradiction

private theorem transfer {R : Realized C P Ty} {fn : Nat} {t : Store} {c : Ctx Ty}
    (old : Within chosen b act s) (hb : R.prog[fn]? = some b)
    (form : programFormed R.tc R.pr R.prog = true) (body : c.body = b)
    (entries : entryHeld c t act [.transfer fn b.params.length] = true)
    (copies : transferLeaves c s t act [.transfer fn b.params.length] = true)
    (empty : noPreparedRefs t act = true) : Within chosen b act t := by
  intro e he hw x slot h hr q hq
  rcases slot with rfl | ⟨i, _, _, rfl⟩
  · have rows : rowsOnRefParams R.prog = true := by
      unfold programFormed at form
      simp only [Bool.and_eq_true] at form
      exact form.2.1
    have par := List.all_eq_true.mp (List.all_eq_true.mp rows b (List.mem_of_getElem? hb)) e he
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
        exact old e he hw _ (.inr ⟨i, ty, hi, rfl⟩) arg ha q hq
  · obtain ⟨ts, ht⟩ := has_targets hq
    have none := List.all_eq_true.mp empty _ (ov_root?_mem hr)
    simp [Creation.argument_name, ht] at none

variable {R : Realized C P Ty} {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
  {t : Store} {evs : List RowEvent} {ctl : Control P} {fn : Nat}

/-- A surviving reference at a different activation cannot have been
installed by this row. At this activation a transfer changes the whole
entry set together, and an ordinary node can only prepare arguments. -/
private theorem Within.row (old : Within chosen b act m.store) (hb : R.prog[fn]? = some b)
    (reach : R.Reached m) (run : RunningFrame R.code R.env m sid st f)
    (here : f.act = act → ∃ j, R.nodeOf f.point = some (fn, j))
    (res : R.result m st f = .ok t evs ctl) : Within chosen b act t := by
  obtain ⟨g, j, hn, hz⟩ := realizes_at reach.1 run
  have ok := res
  unfold Realized.result at ok
  rw [ok] at hz
  obtain ⟨c, input, node, hat, hx, hl⟩ := stepRealizes_ok hz
  have path : ∃ row, RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row t evs := by
    refine execRow_induction _ _ _ _ _ _ ok (fun s acc => ∃ row,
      RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row s acc) ⟨_, .entry⟩ ?_
    exact fun path step _ _ => ⟨_, .step path step⟩
  obtain ⟨row, path⟩ := path
  have claims a value (mem : RowEvent.access a value ∈ evs) (hc : a.claim = true) :
      (value.bind Held.targets).isNone = true := by
    simp only [stepActs, Bool.and_eq_true] at hx
    have all := List.all_eq_true.mp hx.1.1.1 _ mem
    simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at all
    exact all.1
  intro e he hw x slot h hr q hq
  obtain ⟨ts, ht⟩ := has_targets hq
  rcases path.reference_origin claims hr ht with prior | bind
  · exact old e he hw x slot h prior q hq
  have eq : f.act = act := by
    have recs := (stepLeaves_parts hl).1
    simp only [refBindsMatch, Bool.and_eq_true] at recs
    rcases matchRefRecords_origin recs.2 bind with ⟨_, _, eq, _⟩ | other
    · exact (Root.binding.inj eq).1.symm
    rcases Bool.or_eq_true_iff.mp other with tr | atm
    · exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp tr).1).symm
    · obtain ⟨_, _, _, _, eq⟩ := atomicBindMatches_root atm
      exact (Root.binding.inj eq).1.symm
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
    exact ordinary
      { R := R, m := m, strand := sid, st := st, f := f, fn := g, j := j, b := b
        node := node, input := input, output := _, store := t, events := evs, ctl := ctl
        reached := reach, running := run, point := hn, body := hb, atNode := hnd, ordinary := htr
        state := Realized.stateAt_of hb hi
        out := Realized.outAt_of (R := R) hb (pass.atNode lt).after
        result := res } old he hw slot ht bind hq
  | true =>
    have formed := nodeFormed_of_programFormed reach.1.2.1 hat
    have single := SelfTransfer.singleton reach.1.2.2.2.1 hb hnd formed htr
    obtain ⟨_, _, _, ent, copy, _, _, _, empty⟩ := stepLeaves_parts hl
    rw [single] at ent copy empty
    exact transfer (R := R) old hb reach.1.2.1 rfl ent copy empty e he hw x slot h hr q hq

end CallScope
end Kernel
