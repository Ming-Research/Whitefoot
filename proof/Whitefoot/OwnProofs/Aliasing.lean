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

omit [DecidableEq Ty] in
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
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
          exact List.mem_map.mpr ⟨u, hu, by cases u <;> simp [Loc.extend, RPlace.extend]⟩
        · obtain rfl := List.mem_singleton.mp hl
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
    · rw [ReleaseOwners.arg_inj eq]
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
      have root : ∃ y, l.known.root = .refParam y := by
        cases l with
        | path path | cover path _ _ => cases path with
          | mk r steps => cases r <;> simp [Loc.fromRefParam, Loc.known] at fromEntry ⊢
      have cover := ReleaseOwners.check_at (R := d.R) _
        (Bool.and_eq_true_iff.mp rows).2 d.body d.atNode d.state events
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
    (bind : RowEvent.refBind (.binding d.f.act x) ts held.support ∈ d.events)
    {q : Place} (hq : q ∈ ovPlaces (rowSels e.path.steps held.sel?)) : Under chosen q := by
  have reserved : machineName x = true := by
    rcases slot with rfl | ⟨i, _, _, rfl⟩
    · exact Creation.entry_machine _
    · exact Creation.argument_machine i
  have recs := (stepLeaves_parts d.stepChecks.2).refBindsMatch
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

omit [Code C P] in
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
    have recs := (stepLeaves_parts hl).refBindsMatch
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
    have facts := stepLeaves_parts hl
    have ent := facts.entryHeld
    have copy := facts.transferLeaves
    have empty := facts.noPreparedRefs
    rw [single] at ent copy empty
    exact transfer (R := R) old hb reach.1.2.1 rfl ent copy empty e he hw x slot h hr q hq

omit [DecidableEq Ty] in
private theorem Within.plain (old : Within chosen b act s) (steps : StackOrder.Plain s t) :
    Within chosen b act t := by
  induction steps with
  | refl => exact old
  | put_plain _ put plain ih =>
    intro e he hw x slot h hr q hq
    obtain ⟨ts, ht⟩ := has_targets hq
    rcases reference_after_put put hr ht with prior | ⟨_, eq⟩
    · exact ih e he hw x slot h prior q hq
    · rw [plain h eq] at ht
      contradiction
  | drop _ a ih =>
    intro e he hw x slot h hr
    by_cases eq : act = a
    · subst a
      rw [FrameStep.root?_drop_self] at hr
      contradiction
    · rw [FrameStep.root?_drop_other _ _ (fun _ he => eq (Root.binding.inj he).1)] at hr
      exact ih e he hw x slot h hr

omit [DecidableEq Ty] in
private theorem Within.bind (old : Within chosen b act s) {a : ActId} (ne : act ≠ a)
    (args : List (String × Held)) : Within chosen b act (bindArgs s a args) := by
  intro e he hw x slot h hr
  rw [(FrameStep.bindArgs_roots s a args).2 _ (fun _ he => ne (Root.binding.inj he).1)] at hr
  exact old e he hw x slot h hr

/-! ## The frame above the original caller -/

open Strands

private structure Call where
  strand : StrandId
  depth : Nat
  act : ActId
  fn : Nat
  positive : 0 < act.2

variable {w : Call} {nodes : P → Option (Nat × Nat)} {xs : List (Strand P)}
  {fs gs : List (Frame P)} {x y : Strand P}

private def Away (w : Call) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, f.act ≠ w.act

private def Marked (w : Call) (nodes : P → Option (Nat × Nat)) (fs : List (Frame P)) : Prop :=
  ∃ above g below, fs = above ++ g :: below ∧ below.length = w.depth ∧ Away w above ∧
    g.act = w.act ∧ ∃ j, nodes g.point = some (w.fn, j)

private def Located (w : Call) (nodes : P → Option (Nat × Nat)) (xs : List (Strand P)) : Prop :=
  (∃ x, strandAt xs w.strand = some x ∧ Marked w nodes x.frames) ∧
  ∀ y ∈ xs, y.id ≠ w.strand → Away w y.frames

private def Deep (w : Call) (xs : List (Strand P)) : Prop :=
  ∀ y, strandAt xs w.strand = some y → w.depth < y.frames.length

private theorem Located.top (loc : Located w nodes xs) (hs : strandAt xs sid = some st)
    (fr : st.frames = f :: fs) (eq : f.act = w.act) : ∃ j, nodes f.point = some (w.fn, j) := by
  obtain ⟨mem, id⟩ := strandAt_some hs
  have same : sid = w.strand := by
    apply Classical.byContradiction
    intro ne
    exact loc.2 st mem (by rwa [id]) f (by rw [fr]; exact List.mem_cons_self) eq
  obtain ⟨x, hx, above, g, below, shape, _, away, _, point⟩ := loc.1
  rw [same, hx] at hs
  cases Option.some.inj hs
  rw [fr] at shape
  cases above with
  | nil => cases shape; exact point
  | cons a l =>
    cases shape
    exact (away _ List.mem_cons_self eq).elim

private theorem Located.counted (loc : Located w R.nodeOf m.strands) (reach : R.Reached m) :
    w.act.2 < (m.counts w.act.1).acts := by
  obtain ⟨x, hx, above, g, below, shape, _, _, eq, _⟩ := loc.1
  have mem : g ∈ x.frames := by simp [shape]
  rw [← eq]
  exact StackOrder.counted reach (strandAt_some hx).1 mem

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
    (deep : w.depth < gs.length) : Marked w nodes gs := by
  induction move with
  | same => exact old
  | @top f g rest act point =>
    obtain ⟨above, a, below, shape, len, away, eq, j, hj⟩ := old
    cases above with
    | nil =>
      cases shape
      exact ⟨[], g, rest, rfl, len, away, act.trans eq, point _ _ hj⟩
    | cons a' tail =>
      cases shape
      refine ⟨g :: tail, a, below, rfl, len, ?_, eq, j, hj⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [act]
        exact away _ List.mem_cons_self
      · exact away z (List.mem_cons_of_mem _ hz)
  | @push fs gs g prev size fresh ih =>
    have lt : w.depth < gs.length := by
      obtain ⟨above, a, below, shape, len, _⟩ := old
      rw [size, shape, List.length_append, List.length_cons, len]
      omega
    obtain ⟨above, a, below, shape, len, away, eq, here⟩ := ih old lt
    refine ⟨g :: above, a, below, by simp [shape], len, ?_, eq, here⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fresh
    · exact away z hz
  | pop =>
    obtain ⟨above, a, below, shape, len, away, eq, here⟩ := old
    cases above with
    | nil => cases shape; omega
    | cons _ tail =>
      cases shape
      exact ⟨tail, a, below, rfl, len, fun z hz => away z (List.mem_cons_of_mem _ hz), eq, here⟩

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
    (loc : Located w nodes m.strands) (count : w.act.2 < (m.counts w.act.1).acts)
    (hs : strandAt m.strands sid = some st) (fr : st.frames = f :: fs)
    (id : x.id = st.id) (xf : x.frames = st.frames)
    (point : nodes f.point = some (g, j)) (stays : ControlStays nodes g node ctl)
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
      rw [← eq] at count
      exact Nat.lt_irrefl _ count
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
    obtain ⟨z, hz, _, start, _⟩ := start_strands hc
    have fresh (o : StrandId) : (o, 0) ≠ w.act := by
      intro eq
      have pos := w.positive
      rw [← eq] at pos
      exact Nat.lt_irrefl _ pos
    constructor
    · simp only [applyControl] at hc
      cases hc
      simp only [Machine.setStrand, Machine.emit_store, Machine.setCounts]
      exact old.bind (fresh _).symm args
    · have away : Away w z.frames := by
        intro a ha
        rw [start] at ha
        cases List.mem_singleton.mp ha
        exact fresh _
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
          simp only [Machine.setStrand, StackOrder.begin_store he]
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
  all_goals contradiction

/-! ## Following the call through the execution -/

private def Live (w : Call) (R : Realized C P Ty) (chosen : Place → Prop) (b : Body Ty)
    (m : Machine P) : Prop :=
  Within chosen b w.act m.store ∧ Located w R.nodeOf m.strands

private theorem strandStep (h : R.Reached m) (live : Live w R chosen b m)
    (hb : R.prog[w.fn]? = some b) (hu : stepStrand R.code R.env m sid = .next u effects)
    (deep : Deep w u.strands) : Live w R chosen b u := by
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
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, wait⟩
    · rw [stepStrand_row hend hs hc hex hp hmode] at hu
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hu
      rw [hreach] at hu
      cases hfr : st.frames with
      | nil => simp [hfr] at hu
      | cons f callers =>
        have run : RunningFrame R.code R.env m sid st f := ⟨h.2.2.1, hend, hs, hp, hmode, callers, hfr⟩
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at hu
        | ok t evs ctl =>
          have post := old.row hb h run (loc.top hs hfr) res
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
          exact control (w := w) (b := b) (chosen := chosen) (sid := sid) (st := st)
            (m := M) (x := { st with frames := f :: callers, steps := st.steps + 1 })
            (by rw [hMt]; exact post) (by rw [hMs]; exact loc) (by rw [hMc]; exact loc.counted h)
            (by rw [hMs]; exact hs) hfr rfl hfr.symm point stays applyCtl deep
    · obtain ⟨_, _, _, _, point, _, _, ⟨k, nextAt, _⟩, _⟩ := wait
      obtain ⟨st', h2, id, _, _, _, _, _, _, _, hfr'⟩ :=
        joining_strands hend hs hc hex hp hmode hfr hu
      refine ⟨old.plain (StackOrder.joining_store hend hs hc hex hp hmode .refl
        (StackOrder.result_plain h) hu), change st' h2 id ?_⟩
      rw [hfr, hfr']
      exact .top rfl (nextPoint point ⟨k, nextAt⟩)
    · obtain ⟨_, _, _, _, point, _, _, ⟨k, nextAt, _⟩, _⟩ := wait
      obtain ⟨st', h2, id, _, _, _, _, _, hcase⟩ := atomic_strands hend hs hc hex hp hmode hfr hu
      refine ⟨by rw [StackOrder.atomic_store hend hs hc hex hp hmode hu]; exact old, change st' h2 id ?_⟩
      rcases hcase with ⟨_, same, _⟩ | ⟨_, _, moved⟩
      · rw [same]; exact .same
      · rw [hfr, moved]; exact .top rfl (nextPoint point ⟨k, nextAt⟩)

private theorem duration (hb : R.prog[w.fn]? = some b) (h : R.Reached m)
    (live : Live w R chosen b m) (path : ReachesAbove R.code R.env w.strand w.depth m u) :
    Live w R chosen b u := by
  induction path with
  | refl => exact live
  | step m m' n src step deep _ ih =>
    refine ih ⟨h.1, h.2.1, h.2.2.1.tail step, h.2.2.2⟩ ?_
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some m' := step
      obtain ⟨u, eff, hu⟩ := stepBy_next byStep
      unfold stepBy at byStep
      simp only [hu] at byStep
      split at byStep
      · cases byStep
        exact strandStep (u := u) h live hb hu deep
      · cases byStep
    | host s => exact (StrandsShape.no_production (reached_strands h.1 h.2.2.1) step).elim
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, hst, _⟩ := stepAt_terminate step
      unfold Live
      rw [hs, hst]
      exact live

/-! ## The two ends of the duration -/

private theorem initial {m₀ : Machine P} {st₀ : Strand P} {g₀ : Frame P}
    {args : List (String × Held)} {entry resume : P} {dests : List Place}
    (reach : R.Reached m₀) (run : RunningFrame R.code R.env m₀ w.strand st₀ g₀)
    (row : R.result m₀ st₀ g₀ = .ok t evs (.call entry args dests resume))
    (hs : m.strand? w.strand = some st) (hf : st.frames.head? = some f)
    (len : st.frames.length = w.depth + 1) (point : R.nodeOf f.point = some (w.fn, 0))
    (hb : R.prog[w.fn]? = some b) (names : args.map Prod.fst = b.boundNames)
    (store : m.store = bindArgs t w.act args) (act : f.act = w.act)
    (fresh : w.act = (g₀.origin, (m₀.counts g₀.origin).acts))
    (stacks : m.strands = setL m₀.strands st)
    (selected : ∀ r ∈ b.row, r.cat = .writes →
      ∀ q ∈ selPlaces R.tc (R.val m₀ g₀) m.store w.act r.path.place, chosen q) :
    Live w R chosen b m := by
  constructor
  · intro e he hw x slot h root q hq
    rcases slot with rfl | ⟨i, _, _, rfl⟩
    · refine ⟨q, selected e he hw q ?_, ov_covers_refl q⟩
      rw [ov_selPlaces, concretize_entry, root, Option.bind_some]
      exact hq
    · obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := reach.1
      have missing := ReleaseOwners.no_argument (R := R) (args := args) formed point
        (by simp [hb, names]) i
      have eq : (bindArgs t w.act args).root? (.binding w.act (tempName "arg" i)) =
          t.root? (.binding w.act (tempName "arg" i)) :=
        bind_fold_other args (t.beginActivation w.act) missing
      rw [store, eq] at root
      have inv := FrameStep.inv_reaches run.1 (FrameStep.inv_start R.code)
      obtain ⟨bound, acts, _⟩ := FrameStep.execRow_frame _ _ _ _ _ _ row inv.bound
      have mem := bound w.act (tempName "arg" i) (by rw [root]; rfl)
      rw [acts] at mem
      have lt := (inv.acts w.act mem).1
      rw [fresh] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · refine ⟨⟨st, hs, ?_⟩, ?_⟩
    · cases shape : st.frames with
      | nil => simp [shape] at hf
      | cons a rest =>
        simp only [shape, List.head?_cons, Option.some.injEq] at hf
        subst a
        exact ⟨[], f, rest, rfl, by simpa [shape] using len, by simp [Away], act, 0, point⟩
    · intro y hy
      rw [stacks] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      split
      · exact fun ne => (ne (strandAt_some hs).2).elim
      · intro _ a ha eq
        have lt := StackOrder.counted reach hz ha
        rw [eq, fresh] at lt
        exact Nat.lt_irrefl _ lt

omit [DecidableEq Ty] in
private theorem finish {j : Nat} (live : Live w R chosen b m)
    (run : RunningFrame R.code R.env m w.strand st f) (point : R.nodeOf f.point = some (fn, j))
    (len : st.frames.length = w.depth + 1) :
    fn = w.fn ∧ Within chosen b f.act m.store := by
  obtain ⟨y, hy, above, a, below, shape, size, _, eq, k, here⟩ := live.2.1
  have hs : strandAt m.strands w.strand = some st := run.2.2.1
  rw [hs] at hy
  cases Option.some.inj hy
  rw [shape, List.length_append, List.length_cons] at len
  have empty : above = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨rest, fr⟩ := run.2.2.2.2.2
  rw [empty, List.nil_append, fr] at shape
  have same := (List.cons.inj shape).1
  rw [← same, point] at here
  exact ⟨(Prod.mk.inj (Option.some.inj here)).1, by rw [same, eq]; exact live.1⟩

end CallScope

open CallScope in
/-- OWN-9 and EFF-5. Each external write of the callee is covered by
a declared path selected in the store and valuation of the original call. -/
theorem callAliasing : CallAliasing := by
  intro C P Ty _ _ R m₀ m₁ m s st₀ st g₀ f fn' j' fn j store₀ evs₀ entry resume args dests
    b' node' e callee writes run₀ point₀ row hb' hn' last called step path hr run len
    store evs ctl res a ha hw ho
  have reach := Realized.reached_of_premises hr.1
  obtain ⟨st₁, f₁, b, hs, hf, size, point, hb, names, bound, fresh, stacks, selected⟩ :=
    entry_places_selected reach.1 run₀ point₀ row hb' hn' last called step
  have pos : 0 < f₁.act.2 := by
    rw [fresh]
    exact (FrameStep.inv_reaches run₀.1 (FrameStep.inv_start R.code)).first _
  let w : Call := ⟨s, st₀.frames.length, f₁.act, callee, pos⟩
  let chosen := fun p => ∃ path ∈ writes, p ∈ selPlaces R.tc (R.val m₀ g₀) store₀ g₀.act path
  have before : R.Reached m₀ := ⟨reach.1, reach.2.1, run₀.1, reach.2.2.2⟩
  have after : R.Reached m₁ :=
    ⟨reach.1, reach.2.1, run₀.1.tail (s := .strand s) step, reach.2.2.2⟩
  have start : Live w R chosen b m₁ := by
    refine initial before run₀ row hs hf size point hb names bound rfl fresh stacks ?_
    intro r he wr q hq
    obtain ⟨p, hp, eq⟩ := selected r he wr
    rw [eq] at hq
    exact ⟨p, hp, hq⟩
  have live := duration (w := w) hb after start path
  obtain ⟨same, within⟩ := finish live run hr.2.2 len
  have body : R.prog[fn]? = some b := by rw [same]; exact hb
  refine writes_under_call hr body ?_ res ha hw ho
  intro r he wr q hq
  obtain ⟨p, ⟨written, mem, hp⟩, covers⟩ := within.entry R.tc (R.val m f) he wr hq
  exact ⟨written, mem, p, hp, covers⟩

end Kernel
