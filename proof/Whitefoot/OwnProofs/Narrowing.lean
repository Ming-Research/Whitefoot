module

public import Whitefoot.OwnProofs.ArgumentWords
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.OwnProofs.ExitExclusive
public import Whitefoot.OwnProofs.Resolution
public import Whitefoot.OwnProofs.RowPrefixReferences
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.StateLanding
public import Whitefoot.OwnProofs.StructuralRow
public import Whitefoot.OwnProofs.WrittenRoots

/-!
# What a live activation may write only narrows

The `writes` entries of an activation's body select places from its entry
bindings. While the activation is on its stack, no step of any strand widens
that selection: a row installs no reference in an entry binding, and only
references still present in the store can contribute a selection.

The same holds of the structural entries alone (`Part`): the row check covers
each structural substituted entry with structural entries
(`structuralWritesCovered`).

`Within.row` is the step of a row and `step_at` that of a strand. The call
proof follows a whole call with them (`Aliasing.lean`), and the proofs of the
waiting frames one step (`Waiting.lean`, `Suspended.lean`).
-/

@[expose] public section


namespace Kernel
namespace CallScope

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The original call selects the places satisfying `chosen`. -/
def Under (chosen : Place → Prop) (q : Place) : Prop :=
  ∃ p, chosen p ∧ p.covers q = true

def Within (chosen : Place → Prop) (b : Body Ty) (act : ActId) (s : Store) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ h, s.root? (.binding act (entryName e.path.param)) = some h →
    ∀ q ∈ ovPlaces (rowSels e.path.steps h.sel?), Under chosen q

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
    exact h e he hw held hr q (FirstEvent.row_places hq)

/-! ## Substituting an argument into an entry -/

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

/-! ## The row that installs a reference -/

/-- A row records no reference for a reserved name: a source binding and an
atomic statement's binding have source names. -/
theorem reserved_unrecorded (d : RowWhole C P Ty) {x : String} {ts : List Place} {support : RefSupport}
    (reserved : machineName x = true)
    (bind : RowEvent.refBind (.binding d.f.act x) ts support ∈ d.events) : False := by
  have recs := (stepLeaves_parts d.stepChecks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  rcases matchRefRecords_origin recs.2 bind with ⟨cap, hc, eq, _⟩ | atm
  · have written := d.source_binding_written hc
    rw [← (Root.binding.inj eq).2, reserved] at written
    contradiction
  · obtain ⟨y, e, last, begun, eq⟩ := atomicBindMatches_root atm
    obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
    have hy : machineName y = false := ReleaseOwners.event_names names (List.mem_of_getElem? d.body)
      _ (List.mem_of_getElem? d.atNode) _ (Ev.mem_of_getLast? last) y (Ev.begun_names begun)
    rw [← (Root.binding.inj eq).2, reserved] at hy
    contradiction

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
  obtain ⟨x, _, _, _, eq⟩ := atomicBindMatches_root other
  exact ⟨x, eq⟩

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
theorem Within.plain (old : Within chosen b act s) (steps : StackOrder.Plain s t) :
    Within chosen b act t := by
  intro e he hw h hr q hq
  obtain ⟨ts, ht⟩ := has_targets hq
  exact old e he hw h (plain_reference steps hr ht) q hq

omit [DecidableEq Ty] in
theorem Within.bind (old : Within chosen b act s) {a : ActId} (ne : act ≠ a)
    (args : List (String × Held)) : Within chosen b act (bindArgs s a args) := by
  intro e he hw h hr
  rw [(FrameStep.bindArgs_roots s a args).2 _ (fun _ he => ne (Root.binding.inj he).1)] at hr
  exact old e he hw h hr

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

/-- A row installs no reference in an entry binding, of its own activation or
of another. -/
theorem EntriesFrom.row {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m sid st f)
    (res : R.result m st f = .ok t evs ctl) (a : ActId) : EntriesFrom m.store t a := by
  intro x w ts hr ht
  rcases row_reference reach run res hr ht with prior | ⟨⟨_, eq⟩, bind⟩
  · exact prior
  obtain ⟨rfl, _⟩ := Root.binding.inj eq
  obtain ⟨g, j, hn, hz⟩ := realizes_at reach.1 run
  have ok := res
  unfold Realized.result at ok
  rw [ok] at hz
  obtain ⟨c, input, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨body, hb, hi, hnd, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
  exact (reserved_unrecorded (StepRow.whole
    { R := R, m := m, strand := sid, st := st, f := f, fn := g, j := j, b := body
      node := node, input := input, output := _, store := t, events := evs, ctl := ctl
      runs := reach.bare, running := run, point := hn, body := hb, atNode := hnd
      state := Realized.stateAt_of hb hi
      out := SeqRun.outAt_of (R := R) hb (pass.atNode lt).after
      result := res }) (Creation.entry_machine x) bind).elim

/-- A row leaves what the entries of an activation select. -/
theorem Within.row (old : Within chosen b act m.store) {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : R.Running m sid st f) (res : R.result m st f = .ok t evs ctl) :
    Within chosen b act t := by
  intro e he hw h hr q hq
  obtain ⟨ts, ht⟩ := has_targets hq
  exact old e he hw h (EntriesFrom.row reach run res act _ _ ts hr ht) q hq

/-- A row that keeps its entry targets leaves those a location selects from as
they were when it started. -/
theorem entry_selection (d : RowWhole C P Ty) (kept : EntriesFrom d.m.store d.store d.f.act) {l : Loc Ty} {q : Place}
    (nd : l.known.hasDeref = false)
    (stored : l.stored d.R.tc (d.R.val d.m d.f) d.store d.f.act q = true) :
    ∀ name, l.known.root = .refParam name →
      rootSel d.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  intro name root
  obtain ⟨r, hr, _⟩ := storedRoot nd stored
  rw [root] at hr
  cases held : d.store.root? (.binding d.f.act (entryName name)) with
  | none =>
    simp only [rootSel, held] at hr
    exact absurd hr ov_reach_none
  | some v =>
    cases v with
    | owned v =>
      simp only [rootSel, held] at hr
      exact absurd hr ov_reach_none
    | ref x => simp only [rootSel, held, kept name _ _ held rfl]
    | range x es => simp only [rootSel, held, kept name _ _ held rfl]

/-! ## The transfer that replaces the activation -/

/-- At a self-tail transfer, the parameter of each `writes` entry of the
function takes at its entry binding a reference formed from one argument. What
the entry selects through it lies under what an entry of `row` selects in the
replaced activation, wherever `row` accounts for the entry substituted with the
argument: every location of the argument is under a reference parameter's target
(`tailArgsFromParams`), so none is a binding or a state [EFF-5, FN-10]. -/
theorem tail_passed (d : RowWhole C P Ty) {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry args rel) :
    ∃ sa eargs, tailCallArgs d.context d.input d.node.evs = some (sa, eargs) ∧
      ∀ r ∈ d.b.row, r.cat = .writes → ∃ h p sel i t, (entryName r.path.param, h) ∈ args ∧
        h.sel? = some sel ∧
        resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some sel ∧
        eargs[i]? = some (.ref p) ∧ d.b.params[i]? = some (r.path.param, t, .ref) ∧
        (i, RowCat.writes, r.path.subst p) ∈ substRow d.b eargs 0 ∧
        ∀ row : List RowEntry, (∀ l ∈ resolve sa (r.path.subst p),
            underRow d.context.tc d.context.proves row true l = true) →
          ∀ q ∈ ovPlaces (rowSels r.path.steps h.sel?), ∃ e ∈ row, e.cat = .writes ∧
            ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
              z.covers q = true := by
  have res := d.ran
  rw [ctl] at res
  have same : EntriesFrom d.m.store d.store d.f.act := EntriesFrom.row d.reached d.running res _
  obtain ⟨a, sa, eargs, state, first, all⟩ := tail_writes d.reached.1 d.running d.point res d.body d.atNode
  obtain rfl : a = d.input := Option.some.inj (state.symm.trans d.state)
  refine ⟨sa, eargs, first, fun r hr hw => ?_⟩
  obtain ⟨pre, ws, dest, post, events, stEq, _⟩ := StateLanding.tail_split d first
  have params := StackOrder.tail_params d.reached.1 d.nodeAtNode first
  obtain ⟨h, p, sel, i, t, mem, hsel, formed, written, passed, param, ts, ht, l, hl, holds⟩ := all r hr
  rw [hw] at written
  have through : l.throughMeasure = false := by
    refine PassesArgs.noMeasure_at (off := 0) (.inl ⟨d.fn, ws, dest, true, rfl, rfl, d.body⟩)
      (measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) events)
      passed (by simpa using param) (List.any_eq_true.mpr ⟨r, hr, by simp [hw]⟩) ?_
    rw [stEq, (d.capturePositions pre).2.2.1] at hl
    exact hl
  refine ⟨h, p, sel, i, t, mem, hsel, formed, passed, param, written, fun row under q hq => ?_⟩
  have covered := under _ (resolve_subst hl r.path)
  have stored := FirstEvent.extend_stored ht holds through hq
  have nd : (l.extend (r.path.steps.map RowStep.toStepR)).known.hasDeref = false := by
    have h := covered
    unfold underRow at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  obtain ⟨x, known, _⟩ := StackOrder.param_known
    (List.all_eq_true.mp (params p (List.mem_of_getElem? passed)).1 l hl)
  have root : (l.extend (r.path.steps.map RowStep.toStepR)).known.root = .refParam x := by
    rw [← known]
    cases l <;> rfl
  rcases WriteSource.location_source d.toRowRun covered stored (entry_selection d same nd stored) with
    found | ⟨_, other, _⟩ | ⟨_, _, other, _⟩
  · exact found
  · rw [root] at other
    cases other
  · rw [root] at other
    cases other

/-- The row of the function accounts for each entry a self-tail call
substitutes (`rowsCover`). -/
theorem tail_under (d : RowWhole C P Ty) {sa : AState Ty} {eargs : List (Arg Ty)}
    (first : tailCallArgs d.context d.input d.node.evs = some (sa, eargs)) {i : Nat} {p : RPlace Ty}
    (written : (i, RowCat.writes, p) ∈ substRow d.b eargs 0) :
    ∀ l ∈ resolve sa p, underRow d.context.tc d.context.proves d.b.row true l = true := by
  obtain ⟨pre, ws, dest, post, events, rfl, _⟩ := StateLanding.tail_split d first
  obtain ⟨_, _, _, _, _, rows, _⟩ := d.reached.1
  unfold rowsCover at rows
  have checked := ReleaseOwners.check_at (R := d.R) _ (Bool.and_eq_true_iff.mp rows).2 d.body d.atNode d.state events
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  simp only [Ev.calledRow, d.body, Option.map_some] at cover
  rw [(d.capturePositions pre).2.2.1]
  exact List.all_eq_true.mp (List.all_eq_true.mp cover (i, .writes, p) written)

/-- The structural entries of the row account for each structural entry a
self-tail call substitutes (`structuralWritesCovered`). -/
theorem tail_under_structural (d : RowWhole C P Ty) {sa : AState Ty} {eargs : List (Arg Ty)}
    (first : tailCallArgs d.context d.input d.node.evs = some (sa, eargs)) {i : Nat} {p : RPlace Ty}
    (written : (i, RowCat.writes, p) ∈ substRow d.b eargs 0) (parts : d.b.structural d.R.tc p = true) :
    ∀ l ∈ resolve sa p,
      underRow d.context.tc d.context.proves (d.b.structuralRow d.R.tc).row true l = true := by
  obtain ⟨pre, ws, dest, post, events, rfl, _⟩ := StateLanding.tail_split d first
  obtain ⟨_, _, _, _, _, rows, _⟩ := d.reached.1
  have rows := (Bool.and_eq_true_iff.mp rows).1
  unfold structuralWritesCovered at rows
  have checked := ReleaseOwners.check_at (R := d.R) _ rows d.body d.atNode d.state events
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  simp only [Ev.calledRow, d.body, Option.map_some] at cover
  rw [(d.capturePositions pre).2.2.1]
  have one := List.all_eq_true.mp cover (i, .writes, p) written
  have write : (RowCat.writes != .writes) = false := by decide
  simp only [write, parts, Bool.not_true, Bool.false_or] at one
  exact List.all_eq_true.mp one

/-- What the activation a self-tail transfer begins may write lies under what
the replaced one may [FN-10]. -/
theorem Within.tail (d : RowWhole C P Ty) {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry args rel)
    (old : Within chosen d.b d.f.act d.m.store) (fresh : ActId) :
    Within chosen d.b fresh (bindArgs d.store fresh args) := by
  have res := d.ran
  rw [ctl] at res
  obtain ⟨_, _, nodup, _⟩ := tail_binds d.reached.1 d.running d.point d.body d.atNode res
  obtain ⟨sa, eargs, first, all⟩ := tail_passed d ctl
  intro e he hw h hr q hq
  obtain ⟨v, p, _, i, _, mem, _, _, _, _, written, cover⟩ := all e he hw
  rw [Kernel.bindArgs_root nodup mem] at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨e', he', hw', z, hz, cz⟩ := cover d.b.row (tail_under d first written) q hq
  obtain ⟨c, hc, cc⟩ := old.entry he' hw' hz
  exact ⟨c, hc, ov_covers_trans cc cz⟩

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

/-- The stack still has the frame: it is above the depth. -/
def Deep (w : Call) (xs : List (Strand P)) : Prop :=
  ∀ y, strandAt xs w.strand = some y → w.depth < y.frames.length

/-- The stack still has a frame at the depth, or the activation itself. -/
def Stays (w : Call) (xs : List (Strand P)) : Prop :=
  ∀ y, strandAt xs w.strand = some y → w.depth < y.frames.length ∨ ∃ z ∈ y.frames, z.act = w.act

theorem Located.top (loc : Located w nodes xs) (hs : strandAt xs sid = some st)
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

theorem Located.allocated {now : Prop} (loc : Located w R.nodeOf m.strands) {K : Machine P → Prop} (reach : R.ReachedOver now K m) :
    FrameStep.Allocated m w.act := by
  obtain ⟨x, hx, above, g, below, shape, _, _, _, eq, _⟩ := loc.1
  have mem : g ∈ x.frames := by simp [shape]
  rw [← eq]
  exact reach.2.2.1.allocated (strandAt_some hx).1 mem

theorem Located.allocated (loc : Located w R.nodeOf m.strands) (reach : R.Reached m) :
    FrameStep.Allocated m w.act := by
  obtain ⟨x, hx, above, g, below, shape, _, _, _, eq, _⟩ := loc.1
  have mem : g ∈ x.frames := by simp [shape]
  have found := (strandAt_some hx).1
  refine ⟨loc.counted reach, ?_⟩
  rw [← eq, ← StackOrder.frameOrigin reach found g mem]
  exact (FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)).frames x found g mem

/-- How a control can change a stack. A pushed frame has a fresh
activation. The depth bound below will rule out popping the marked frame. -/
inductive Move (w : Call) (nodes : P → Option (Nat × Nat)) :
    List (Frame P) → List (Frame P) → Prop where
  | same {fs : List (Frame P)} : Move w nodes fs fs
  | top {f g : Frame P} {rest : List (Frame P)} (act : g.act = f.act)
      (point : ∀ n j, nodes f.point = some (n, j) → ∃ k, nodes g.point = some (n, k)) :
      Move w nodes (f :: rest) (g :: rest)
  | swap {f g : Frame P} {rest : List (Frame P)} (other : f.act ≠ w.act) (fresh : g.act ≠ w.act) :
      Move w nodes (f :: rest) (g :: rest)
  | push {fs gs : List (Frame P)} {g : Frame P} (prev : Move w nodes fs gs) (size : gs.length = fs.length)
      (fresh : g.act ≠ w.act) : Move w nodes fs (g :: gs)
  | pop {f : Frame P} {rest : List (Frame P)} : Move w nodes (f :: rest) rest

theorem Move.away (move : Move w nodes fs gs) (old : Away w fs) : Away w gs := by
  induction move with
  | same => exact old
  | top act _ =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [act]
      exact old _ List.mem_cons_self
    · exact old z (List.mem_cons_of_mem _ hz)
  | swap _ fresh =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fresh
    · exact old z (List.mem_cons_of_mem _ hz)
  | push _ _ fresh ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fresh
    · exact ih old z hz
  | pop => exact fun z hz => old z (List.mem_cons_of_mem _ hz)

theorem Move.marked (move : Move w nodes fs gs) (old : Marked w nodes fs)
    (deep : w.depth < gs.length ∨ ∃ z ∈ gs, z.act = w.act) : Marked w nodes gs := by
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
  | @swap f g rest other fresh =>
    obtain ⟨above, a, below, shape, len, away, older, eq, j, hj⟩ := old
    cases above with
    | nil =>
      cases shape
      exact (other eq).elim
    | cons a' tail =>
      cases shape
      refine ⟨g :: tail, a, below, rfl, len, ?_, older, eq, j, hj⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact fresh
      · exact away z (List.mem_cons_of_mem _ hz)
  | @push fs gs g prev size fresh ih =>
    have kept : w.depth < gs.length := by
      obtain ⟨above, a, below, shape, len, _⟩ := old
      rw [size, shape, List.length_append, List.length_cons, len]
      omega
    obtain ⟨above, a, below, shape, len, away, older, eq, here⟩ := ih old (.inl kept)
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

theorem Located.set (loc : Located w nodes xs) (hs : strandAt xs sid = some x)
    (id : y.id = x.id) (move : Move w nodes x.frames y.frames)
    (deep : Stays w (setL xs y)) : Located w nodes (setL xs y) := by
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

theorem Located.append (loc : Located w nodes xs) (away : Away w y.frames) :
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
/-- A join and an atomic begin
keep their point until the corresponding waiting step finishes. -/
private theorem control {g j : Nat} {node : Node Ty} {env : Env} {accs : List Access}
    {eff : List Effect} (old : Within chosen b w.act m.store)
    (loc : Located w nodes m.strands) (numbered : FrameStep.Allocated m w.act)
    (hs : strandAt m.strands sid = some st) (fr : st.frames = f :: fs)
    (id : x.id = st.id) (xf : x.frames = st.frames)
    (point : nodes f.point = some (g, j)) (stays : ControlStays nodes g node ctl)
    (vals : HostCalls.supplied env m f.origin ctl)
    (hc : applyControl env m x f fs ctl accs eff = .next u effects) (deep : Stays w u.strands)
    (other : ∀ entry args rel, ctl ≠ .tail entry args rel) :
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
  case close handle dest n =>
    obtain ⟨mc, _, closed, same, strands⟩ := ctlClose_strands hc
    refine ⟨?_, replace _ strands id (.top rfl (nextPoint point stays))⟩
    rw [same]
    exact old.plain (StackOrder.Plain.close .refl closed)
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
  case tail entry args rel => exact (other entry args rel rfl).elim
  all_goals contradiction

omit [DecidableEq Ty] in
/-- A self-tail transfer of the followed activation goes on at the same depth
in the activation that replaces it, which may write no more; one of another
frame replaces that frame alone. -/
private theorem transfer {g j : Nat} {env : Env} {accs : List Access} {eff : List Effect} {entry : P}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (old : Within chosen b w.act m.store) (loc : Located w nodes m.strands)
    (count : w.act.2 < (m.counts w.act.1).acts)
    (bound : f.act = w.act → (∀ y ∈ u.strands, Away w y.frames) → Within chosen b (f.origin, (m.counts f.origin).acts)
      (bindArgs m.store (f.origin, (m.counts f.origin).acts) args))
    (newer : ∀ y ∈ m.strands, ∀ z ∈ y.frames, z.act ≠ (f.origin, (m.counts f.origin).acts))
    (hs : strandAt m.strands sid = some st) (fr : st.frames = f :: fs) (id : x.id = st.id)
    (point : nodes f.point = some (g, j)) (enters : nodes entry = some (g, 0))
    (hc : applyControl env m x f fs (.tail entry args rel) accs eff = .next u effects)
    (deep : Stays w u.strands) :
    ∃ (a : ActId), Within chosen b a u.store ∧
      Located { w with act := a } nodes u.strands ∧
      (a = w.act ∨ ∀ y ∈ u.strands, Away w y.frames) := by
  have strands := tail_strands hc
  have fresh : w.act ≠ (f.origin, (m.counts f.origin).acts) := by
    intro eq
    rw [eq] at count
    exact Nat.lt_irrefl _ count
  by_cases same : f.act = w.act
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  · obtain ⟨mem, ident⟩ := strandAt_some hs
=======
  · refine ⟨(f.origin, (m.counts f.origin).acts), by rw [tail_store hc]; exact bound same, ?_⟩
    refine And.comm.mp ?_
    obtain ⟨mem, ident⟩ := strandAt_some hs
>>>>>>> de7dcff8b2
    have here : sid = w.strand := by
      apply Classical.byContradiction
      intro ne
      exact loc.2 st mem (by rwa [ident]) f (by rw [fr]; exact List.mem_cons_self) same
    obtain ⟨k, at'⟩ := loc.top hs fr same
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'))
    obtain ⟨z, hz, above, a, below, shape, len, away, older, _⟩ := loc.1
    rw [← here, hs] at hz
    obtain rfl := Option.some.inj hz
    rw [fr] at shape
    have rest : fs = below := by
      cases above with
      | nil => exact (List.cons.inj shape).2
      | cons a' tail =>
        rw [← (List.cons.inj shape).1] at away
        exact (away f List.mem_cons_self same).elim
    have gone : ∀ y ∈ u.strands, Away w y.frames := by
      rw [strands]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      split
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact fresh.symm
        · exact older z (by rw [← rest]; exact hz)
      · rename_i ne
        exact loc.2 v hv fun eq => ne (beq_iff_eq.mpr (eq.trans (id.trans (ident.trans here)).symm))
    refine ⟨(f.origin, (m.counts f.origin).acts),
      by rw [tail_store hc]; exact bound same gone, ?_, .inr gone⟩
    rw [strands]
    refine ⟨⟨_, strandAt_setL_self (here ▸ hs) id.symm, [], _, fs, rfl, by rw [rest]; exact len,
      (fun _ h => nomatch h), ?_, rfl, 0, enters⟩, ?_⟩
    · intro z hz
      exact newer st mem z (by rw [fr]; exact List.mem_cons_of_mem _ hz)
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      split
      · intro ne
        exact (ne (id.trans (ident.trans here))).elim
      · exact fun _ z hz => newer v hv z hz
  · refine ⟨w.act, by rw [tail_store hc]; exact old.bind fresh args, ?_, .inl rfl⟩
    rw [strands] at deep ⊢
    exact loc.set hs id (by rw [fr]; exact .swap same fresh.symm) deep

/-! ## Following the call through the execution -/

/-- The original activation is still at the depth of its call. -/
def Fixed (w : Call) (R : SeqRun C P Ty) (chosen : Place → Prop) (b : Body Ty) (m : Machine P) : Prop :=
  Within chosen b w.act m.store ∧ Located w R.nodeOf m.strands

/-- The frame at the depth of the original callee is of the same function and
may write no more than it did, whether it is that activation or one that
self-tail transfers put in its place. -/
def Live (w : Call) (R : SeqRun C P Ty) (chosen : Place → Prop) (b : Body Ty)
    (m : Machine P) : Prop :=
  ∃ (a : ActId), Fixed { w with act := a } R chosen b m

<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
private theorem step_at (h : R.Reached m)
    (hb : (∀ y ∈ u.strands, Away w y.frames) → R.prog[w.fn]? = some b) (old : Within chosen b w.act m.store)
=======
/-- Following a full row needs its body at replacement. A fixed subset of
entries can also be followed along a path with no such step. -/
def AtTransfer (R : SeqRun C P Ty) (w : Call) (m : Machine P) (b : Body Ty) : Prop :=
  ∀ {s st f store evs entry args rel}, R.Running m s st f →
    R.result m st f = .ok store evs (.tail entry args rel) → R.prog[w.fn]? = some b

private theorem step_at (h : R.Reached m) (hb : AtTransfer R w m b) (old : Within chosen b w.act m.store)
>>>>>>> de7dcff8b2
    (loc : Located w R.nodeOf m.strands) (hu : stepStrand R.code R.env m sid = .next u effects)
    (deep : Stays w u.strands) : ∃ (a : ActId), Within chosen b a u.store ∧
      Located { w with act := a } R.nodeOf u.strands ∧
      (a = w.act ∨ ∀ y ∈ u.strands, Away w y.frames) := by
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
        refine ⟨w.act, old.plain (StackOrder.Plain.release (u := m₃) .refl hr), ?_, .inl rfl⟩
        rw [setStrand_strands, release_strands hr] at deep ⊢
        exact loc.set hs rfl .same deep
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hu
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hu
        cases hu
        refine ⟨w.act, old.plain (StackOrder.life_plain (u := m₃) h hr), ?_, .inl rfl⟩
        rw [setStrand_strands, endOfLife_strands hr] at deep ⊢
        exact loc.set hs rfl .same deep
    | drop a =>
      simp only [pendingStep] at hu
      split at hu
      · cases hu
      · cases hu
        refine ⟨w.act, ?_, ?_, .inl rfl⟩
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
          have post := old.row h run res
          obtain ⟨fn, j, point, hrz⟩ := realizes_at h.1 run
          rw [res] at hrz
          obtain ⟨cx, st0, node, hat, hacts, _⟩ := stepRealizes_ok hrz
          obtain ⟨body, hbody, hi, hnd, rfl⟩ := nodeAt?_some hat
          simp only [stepActs, Bool.and_eq_true] at hacts
          have stays := controlMatches_stays hnd hacts.2
          simp only [hfr, res] at hu
          obtain ⟨M, accs, eff, hMs, hMc, hMt, applyCtl⟩ : ∃ (M : Machine P)
              (accs : List Access) (eff : List Effect), M.strands = m.strands ∧
              (∀ o, M.counts o = m.counts o) ∧ M.store = t ∧
              applyControl R.env M { st with frames := f :: callers, steps := st.steps + 1 }
                f callers ctl accs eff = .next u effects :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hu⟩
          by_cases tail : ∃ entry args rel, ctl = .tail entry args rel
          · obtain ⟨entry, args, rel, rfl⟩ := tail
            refine transfer (w := w) (b := b) (chosen := chosen) (sid := sid) (st := st)
              (m := M) (x := { st with frames := f :: callers, steps := st.steps + 1 })
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
              (by rw [hMt]; exact post) (by rw [hMs]; exact loc) (by rw [hMc]; exact loc.counted h)
              ?_ ?_ (by rw [hMs]; exact hs) hfr rfl point stays applyCtl deep
            · intro same gone
              have hb := hb gone
=======
              (by rw [hMt]; exact post) (by rw [hMs]; exact loc) (by rw [hMc]; exact (loc.allocated h).1)
              ?_ ?_ (by rw [hMs]; exact hs) hfr rfl point stays applyCtl deep
            · intro same
>>>>>>> de7dcff8b2
              obtain ⟨_, at'⟩ := loc.top hs hfr same
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'))
              obtain rfl : body = b := Option.some.inj (hbody.symm.trans hb)
              obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hbody
              rw [hMt]
              exact Within.tail (StepRow.whole
                { R := R, m := m, strand := sid, st := st, f := f, fn := w.fn, j := j, b := body
                  node := node, input := st0, output := _, store := t, events := evs, ctl := .tail entry args rel
                  runs := h.bare, running := run, point := point, body := hbody, atNode := hnd
                  state := Realized.stateAt_of hbody hi
                  out := SeqRun.outAt_of (R := R) hbody (pass.atNode (List.getElem?_eq_some_iff.mp hnd).1).after
                  result := res }) rfl (same.symm ▸ old) _
            · intro y hy z hz eq
              rw [hMs] at hy
              have lt := StackOrder.counted h hy hz
              rw [eq, hMc] at lt
              exact Nat.lt_irrefl _ lt
          obtain ⟨kept, there⟩ := control (w := w) (b := b) (chosen := chosen) (sid := sid) (st := st)
            (m := M) (x := { st with frames := f :: callers, steps := st.steps + 1 })
            (by rw [hMt]; exact post) (by rw [hMs]; exact loc) (by
              have old := loc.allocated h
              exact ⟨by rw [hMc]; exact old.1,
                FrameStep.reservedGrow old.2 fun o => Nat.le_of_eq (by rw [hMc])⟩)
            (by rw [hMs]; exact hs) hfr rfl hfr.symm point stays
            (HostCalls.supplied_counts (funext hMc) (HostCalls.supplied_at h.1 run hc res)) applyCtl deep
            (fun entry args rel eq => tail ⟨entry, args, rel, eq⟩)
          exact ⟨w.act, kept, there, .inl rfl⟩
    · obtain ⟨_, _, _, _, point, _, _, ⟨k, nextAt, _⟩, _⟩ := wait
      obtain ⟨st', h2, id, _, _, _, _, _, _, _, hfr'⟩ :=
        joining_strands hend hs hc hex hp hmode hfr hu
      refine ⟨w.act, old.plain (StackOrder.joining_store hend hs hc hex hp hmode .refl
        (StackOrder.result_plain h) hu), change st' h2 id ?_, .inl rfl⟩
      rw [hfr, hfr']
      exact .top rfl (nextPoint point ⟨k, nextAt⟩)
    · obtain ⟨_, _, _, _, point, _, _, ⟨k, nextAt, _⟩, _⟩ := wait
      obtain ⟨st', h2, id, _, _, _, _, _, hcase⟩ := atomic_strands hend hs hc hex hp hmode hfr hu
      refine ⟨w.act, by rw [StackOrder.atomic_store hend hs hc hex hp hmode hu]; exact old, change st' h2 id ?_, .inl rfl⟩
      rcases hcase with ⟨_, same, _⟩ | ⟨_, _, moved⟩
      · rw [same]; exact .same
      · rw [hfr, moved]; exact .top rfl (nextPoint point ⟨k, nextAt⟩)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting h.1 h.2.2.1 mem hmode
      exact ⟨w.act, old.plain (StackOrder.Plain.resume .refl hend hs hc hex hp hmode vals given hu),
        change _ (resumed_strands hend hs hc hex hp hfr hmode hu) rfl .same, .inl rfl⟩

/-- While the followed activation is on a stack, no transfer has replaced it. -/
theorem part_kept (h : R.Reached m) (old : Within chosen b w.act m.store)
    (loc : Located w R.nodeOf m.strands) (hu : stepStrand R.code R.env m sid = .next u effects)
    (stays : Stays w u.strands) (there : ∃ y ∈ u.strands, ∃ z ∈ y.frames, z.act = w.act) :
    Within chosen b w.act u.store ∧ Located w R.nodeOf u.strands := by
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have present : ¬ (∀ y ∈ u.strands, Away w y.frames) := by
    obtain ⟨y, hy, z, hz, eq⟩ := there
    exact fun gone => gone y hy z hz eq
  obtain ⟨a, kept, at', same | gone⟩ := step_at h (fun gone => (present gone).elim) old loc hu stays
=======
  obtain ⟨a, kept, at', same | gone⟩ := step_at h hb old loc hu stays
>>>>>>> de7dcff8b2
  · subst same
    exact ⟨kept, at'⟩
  · exact (present gone).elim

theorem strandStep (h : R.Reached m) (hb : R.prog[w.fn]? = some b) (live : Live w R chosen b m)
    (hu : stepStrand R.code R.env m sid = .next u effects)
    (deep : Deep w u.strands) : Live w R chosen b u := by
  obtain ⟨a, old, loc⟩ := live
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  obtain ⟨a', kept, at', _⟩ := step_at (w := { w with act := a }) h (fun _ => hb) old loc hu
=======
  obtain ⟨a', kept, at', _⟩ := step_at (w := { w with act := a }) h (fun _ _ => hb) old loc hu
>>>>>>> de7dcff8b2
    fun y hy => .inl (deep y hy)
  exact ⟨a', kept, at'⟩

/-- The host's production writes values and leaves every frame where it is. -/
theorem hostFixed (h : R.Reached m) (live : Fixed w R chosen b m)
    (step : stepAt R.code R.env m (.host sid) = some u) (deep : Stays w u.strands) : Fixed w R chosen b u := by
  obtain ⟨_, _, _, _, _, _, hs, _, _, _, _, same⟩ := HostCalls.produced_strands step
  obtain ⟨old, loc⟩ := live
  refine ⟨old.plain (StackOrder.Plain.production .refl step fun x k d ws n hx mode =>
    (HostCalls.supplied_waiting h.1 h.2.2.1 (List.mem_of_find?_eq_some hx) mode).1), ?_⟩
  rw [same] at deep ⊢
  exact loc.set hs rfl .same deep

theorem hostStep (h : R.Reached m) (live : Live w R chosen b m)
    (step : stepAt R.code R.env m (.host sid) = some u) (deep : Deep w u.strands) : Live w R chosen b u := by
  obtain ⟨a, at'⟩ := live
  exact ⟨a, hostFixed h at' step fun y hy => .inl (deep y hy)⟩
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
=======

omit [DecidableEq Ty] in
theorem shiftFixed (here : R.At m) (live : Fixed w R chosen b m) (sh : R.Shift m sid u) (deep : Stays w u.strands) :
    Fixed w R chosen b u := by
  have strands := sh.strands
  rw [setStrand_strands] at strands
  refine ⟨fun e he writes h root => ?_, ?_⟩
  · obtain ⟨y, hy, above, g, below, shape, _, _, _, eq, _⟩ := live.2.1
    refine live.1 e he writes h ?_
    rw [← root, ← eq]
    exact (sh.bindings here (strandAt_some hy).1 (g := g) (by rw [shape]; simp) (entryName e.path.param)).symm
  · rw [strands] at deep ⊢
    refine live.2.set sh.found (y := SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) rfl ?_ deep
    show Move w R.nodeOf sh.st.frames ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest)
    rw [sh.frames]
    exact .top rfl fun n j point => ⟨j, sh.node.trans point⟩

omit [DecidableEq Ty] in
theorem shiftStep (here : R.At m) (live : Live w R chosen b m) (sh : R.Shift m sid u) (deep : Deep w u.strands) :
    Live w R chosen b u := by
  obtain ⟨a, at'⟩ := live
  exact ⟨a, shiftFixed here at' sh fun y hy => .inl (deep y hy)⟩
>>>>>>> de7dcff8b2

end CallScope
end Kernel
