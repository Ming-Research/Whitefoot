import Whitefoot.OwnProofs.ArgumentWords
import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowOperands
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.StructuralRow

/-!
# What a live activation may write only narrows

The `writes` entries of an activation's body select places from its entry
bindings. While the activation is on its stack, no step of any strand widens
that selection: a row installs no reference in an entry binding, and only
references still present in the store can contribute a selection.

The same holds of the structural entries alone (`Part`): the row check covers
each structural substituted entry with structural entries
(`structuralWritesCovered`).

`Within.row` is the step of a row and `strandStep` that of a strand. The call
proof follows a whole call with them (`Aliasing.lean`), and the proofs of the
waiting frames one step (`Waiting.lean`, `Suspended.lean`).
-/

namespace Kernel
namespace CallScope

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The original call selects the places satisfying `chosen`. -/
def Under (chosen : Place → Prop) (q : Place) : Prop :=
  ∃ p, chosen p ∧ p.covers q = true

def Within (chosen : Place → Prop) (b : Body Ty) (act : ActId) (s : Store) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ h, s.root? (.binding act (entryName e.path.param)) = some h →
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
private theorem reserved_unrecorded (d : RowWhole C P Ty) {x : String} {ts : List Place} {support : RefSupport}
    (reserved : machineName x = true)
    (bind : RowEvent.refBind (.binding d.f.act x) ts support ∈ d.events) : False := by
  have recs := (stepLeaves_parts d.stepChecks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  rcases matchRefRecords_origin recs.2 bind with ⟨cap, hc, eq, _⟩ | atm
  · have written := d.source_binding_written hc
    rw [← (Root.binding.inj eq).2, reserved] at written
    contradiction
  · obtain ⟨y, p, g, last, eq⟩ := atomicBindMatches_root atm
    obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
    have hy : machineName y = false := ReleaseOwners.event_names names (List.mem_of_getElem? d.body)
      _ (List.mem_of_getElem? d.atNode) _ (Ev.mem_of_getLast? last) y (by simp [Ev.names])
    rw [← (Root.binding.inj eq).2, reserved] at hy
    contradiction

variable {R : Realized C P Ty} {m : Machine P} {sid : StrandId} {st : Strand P} {f : Frame P}
  {t : Store} {evs : List RowEvent} {ctl : Control P} {fn : Nat}

/-- A reference the store holds after a row was there before it, or the row
installed it in a binding of its own activation. -/
theorem row_reference {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m sid st f)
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
private theorem Within.plain (old : Within chosen b act s) (steps : StackOrder.Plain s t) :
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
theorem EntriesFrom.row {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m sid st f)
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
      out := Realized.outAt_of (R := R) hb (pass.atNode lt).after
      result := res }) (Creation.entry_machine x) bind).elim

/-- A row leaves what the entries of an activation select. -/
theorem Within.row (old : Within chosen b act m.store) {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m sid st f) (res : R.result m st f = .ok t evs ctl) :
    Within chosen b act t := by
  intro e he hw h hr q hq
  obtain ⟨ts, ht⟩ := has_targets hq
  exact old e he hw h (EntriesFrom.row reach run res act _ _ ts hr ht) q hq

/-! ## The frame above the original caller -/

open Strands

structure Call where
  strand : StrandId
  depth : Nat
  act : ActId
  fn : Nat
  positive : 0 < act.2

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

theorem Located.counted (loc : Located w R.nodeOf m.strands) {K : Machine P → Prop} (reach : R.ReachedWith K m) :
    w.act.2 < (m.counts w.act.1).acts := by
  obtain ⟨x, hx, above, g, below, shape, _, _, _, eq, _⟩ := loc.1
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
/-- A join and an atomic begin
keep their point until the corresponding waiting step finishes. -/
private theorem control {g j : Nat} {node : Node Ty} {env : Env} {accs : List Access}
    {eff : List Effect} (old : Within chosen b w.act m.store)
    (loc : Located w nodes m.strands) (count : w.act.2 < (m.counts w.act.1).acts)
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

def Live (w : Call) (R : Realized C P Ty) (chosen : Place → Prop) (b : Body Ty)
    (m : Machine P) : Prop :=
  Within chosen b w.act m.store ∧ Located w R.nodeOf m.strands

theorem strandStep (h : R.Reached m) (live : Live w R chosen b m)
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
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, wait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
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
          have post := old.row h run res
          obtain ⟨fn, j, point, hrz⟩ := realizes_at h.1 run
          rw [res] at hrz
          obtain ⟨cx, st0, node, hat, hacts, _⟩ := stepRealizes_ok hrz
          obtain ⟨body, hbody, _, hnd, rfl⟩ := nodeAt?_some hat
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
          exact control (w := w) (b := b) (chosen := chosen) (sid := sid) (st := st)
            (m := M) (x := { st with frames := f :: callers, steps := st.steps + 1 })
            (by rw [hMt]; exact post) (by rw [hMs]; exact loc) (by rw [hMc]; exact loc.counted h)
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
      obtain ⟨st', h2, id, _, _, _, _, _, hcase⟩ := atomic_strands hend hs hc hex hp hmode hfr hu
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

end CallScope
end Kernel
