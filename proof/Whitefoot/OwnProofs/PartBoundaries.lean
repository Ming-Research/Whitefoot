import Whitefoot.OwnProofs.CutRow
import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.OwnProofs.ExitGuards
import Whitefoot.OwnProofs.RowBoundary

/-!
# What the store holds at each boundary of a row, completed or stuck (part L4)

`RowBoundary.boundary_sound` proves by one induction over a node's events what
the store holds at each boundary between them, for a `RowContext`. A row that
is stuck has one at each boundary it reached (`Standing.row`): the row that
makes the accesses made there and ends (`CutRow.lean`). So the same induction
gives `RowPart.Boundary` (`partBoundariesHold`), of a cut of any row.
-/

namespace Kernel

namespace EventCut
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}

/-- A root that is none of the running activation's bindings `gone`. -/
def Off (d : RowPart C P Ty) (gone : List String) (R : Root) : Prop := ∀ y ∈ gone, R ≠ .binding d.f.act y

/-- An atomic statement's binding is a reference variable. -/
theorem binder_ref (d : RowPart C P Ty) {x : String} (atomic : x ∈ d.b.atomicBinders) : d.b.isRef x = true := by
  obtain ⟨node, hn, p, g, mem⟩ := Guards.mem_atomicBinders atomic
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body hn mem).1
  simp only [evTyped] at typed
  split at typed
  · rename_i _ _ found _
    simp [Body.isRef, found]
  · cases typed

/-- The declared types of the stack's roots are the same in two stores that
agree but at bindings of the running activation that are no reference
variables. -/
theorem types_since {gone : List String} {s u : Store} (plain : ∀ y ∈ gone, d.b.isRef y = false)
    (same : ∀ R, Off d gone R → u.root? R = s.root? R) :
    d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s := by
  have unique := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
  funext r
  cases r <;> try rfl
  case state o =>
    unfold Realized.rootTy stackRootTy
    apply RowOperands.findSome_congr
    intro g hg
    cases hb : (d.R.nodeOf g.point).bind (fun (fn, _) => d.R.prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply RowOperands.find_congr
        intro x atomic
        rw [same (.binding g.act x)]
        intro y mem eq
        obtain ⟨act, name⟩ := Root.binding.inj eq
        have frame := unique g hg act
        subst g
        have body : b = d.b := by simpa [d.point, d.body] using hb.symm
        subst b
        have ref := binder_ref d atomic
        rw [name, plain y mem] at ref
        cases ref
      rw [eq]

end EventCut

namespace CutRow

open AttemptsRealized RowOwners

/-! ## Captures of a node's first events -/

section Captures
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {act : ActId} {before : Nat → Option Store}

theorem captures_grow : ∀ (es : List (Ev Ty)) (s : CaptureState Ty),
    ∃ more, (es.foldl (captureEvent c val act before) s).rev = more ++ s.rev
  | [], s => ⟨[], rfl⟩
  | e :: es, s => by
    obtain ⟨more, eq⟩ := captures_grow es (captureEvent c val act before s e)
    rw [List.foldl_cons, eq]
    exact ⟨more ++ _, (List.append_assoc ..).symm⟩

/-- A node's first events capture the first of the node's references. -/
theorem captures_first (pre post : List (Ev Ty)) (st : AState Ty) :
    ∃ more, nodeCaptures c val act before st (pre ++ post) = nodeCaptures c val act before st pre ++ more := by
  unfold nodeCaptures capturesThrough
  rw [List.foldl_append]
  obtain ⟨more, eq⟩ := captures_grow post (pre.foldl (captureEvent c val act before) ⟨st, 0, 0, []⟩)
  rw [eq, List.reverse_append]
  exact ⟨_, rfl⟩

end Captures

section Standing
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A cut of a row at the boundary after the events `pre` of its node, before
the event `e`, with the row that stands for it (`Kept`), which ends there. -/
structure Standing (d : RowPart C P Ty) (pre : List (Ev Ty)) where
  e : Ev Ty
  post : List (Ev Ty)
  split : d.node.evs = pre ++ e :: post
  goes : ∀ x ∈ pre, x.endsStep = false
  size : d.made = (nodeAccesses d.widths d.context d.input pre).length
  start : Row P
  path : RowPrefix d.st.reach start d.m.store (.finish (.goto d.f.point)) d.store d.events
  kept : Kept d pre d.events start

/-- Every boundary of the row before an event has such a row. -/
theorem standing_at {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post)
    (at_ : d.At pre) : Nonempty (Standing d pre) := by
  have formed := d.formed
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true, and_assoc] at formed
  have inner := formed.1
  have goes : ∀ x ∈ pre, x.endsStep = false := by
    intro x mem
    have inside : x ∈ d.node.evs.dropLast := by
      rw [split, List.dropLast_append_of_ne_nil (by simp)]
      exact List.mem_append_left _ mem
    simpa using List.all_eq_true.mp inner x inside
  obtain ⟨start, path, kept⟩ := kept_at split goes d.path at_.2 (.finish (.goto d.f.point))
  exact ⟨⟨e, post, split, goes, at_.2, start, path, kept⟩⟩

namespace Standing
variable {d : RowPart C P Ty} {pre : List (Ev Ty)} (h : Standing d pre)

include h in
theorem count : (RowEvent.accesses d.events).length = (nodeAccesses d.widths d.context d.input pre).length := h.size

/-- An access of the row that stands for the cut, with its node's. -/
theorem access {p q : List RowEvent} {a : Access} {v : Option Held} (eq : d.events = p ++ .access a v :: q) :
    ∃ sa u, (nodeAccesses d.widths d.context d.input pre)[(RowEvent.accesses p).length]? = some sa ∧
      h.start.storeBefore d.st.reach d.f.point d.m.store (RowEvent.accesses p).length = some u ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store u d.f.act [a.place] a sa = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store u (d.R.rootTy d.st.frames u) d.f.act p a sa = true := by
  have small : (RowEvent.accesses p).length < (nodeAccesses d.widths d.context d.input pre).length := by
    rw [← h.count, eq, RowEvent.accesses_append, List.length_append]
    simp [RowEvent.accesses]
  have here := List.getElem?_eq_getElem small
  obtain ⟨u, store, matched, held⟩ := h.kept.held p a v q eq _ here
  exact ⟨_, u, here, store, matched, held⟩

include h in
/-- No event before the boundary marks an in-place update's target. -/
theorem unmarked {i : Nat} {sa : SAccess Ty} (at_ : (nodeAccesses d.widths d.context d.input pre)[i]? = some sa) :
    sa.updateTarget = false := by
  obtain ⟨p1, x, p2, left, right, parts, inside, _⟩ := nodeAccesses_at d.widths d.context pre 0 d.input i sa at_
  refine unmarked_event (h.goes x (by rw [parts]; simp)) sa (by rw [inside]; simp)

private theorem compared : rowCompared d.context d.R.prog d.R.nodeOf d.st.frames (d.R.val d.m d.f) d.m.store d.f.act
    (h.start.storeBefore d.st.reach d.f.point d.m.store) d.input pre d.events (.goto d.f.point : Control P) = true := by
  have here := d.here
  unfold attemptRealizes at here
  simp only [Bool.and_eq_true] at here
  have same : ∀ i, i ≤ (nodeAccesses d.widths d.context d.input pre).length →
      snap d i = h.start.storeBefore d.st.reach d.f.point d.m.store i :=
    fun i le => (h.kept.same i le).symm
  have sources := here.1.1.2
  rw [h.split, h.count] at sources
  have formations := (sources_of pre ⟨d.input, 0, 0, []⟩ h.goes same (by
    simp only [Nat.zero_add]
    exact Nat.le_refl _) sources).1
  have variants := d.variants
  rw [h.split] at variants
  unfold rowCompared
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, formations⟩, ?_⟩
  · refine held_of d.events [] _ fun p a v q eq sa static => ?_
    obtain ⟨sa', u, static', store, _, held⟩ := h.access eq
    rw [static] at static'
    cases static'
    rw [List.nil_append, store]
    exact held
  · refine match_of _ _ _ h.count fun i a sa made_ static => ?_
    obtain ⟨row, s, acc, a', added, next, t, rest, path, move, count, eq⟩ :=
      cut_at h.path (List.getElem?_eq_some_iff.mp made_).1
    have same_ := (access_made move eq).1
    rw [count, made_] at same_
    cases same_
    obtain ⟨v, tail, starts⟩ := move.starts
    rw [starts, List.append_assoc, List.cons_append] at eq
    obtain ⟨sa', u, static', store, matched, _⟩ := h.access eq
    rw [count] at static' store
    rw [static] at static'
    cases static'
    rw [store]
    have mark := h.unmarked static
    simp only [Option.any_some]
    have parts := matched
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at parts
    have unmarked := parts.1.1.2.trans mark
    simp only [accessMatches, unmarked, Bool.not_false, Bool.true_or] at matched ⊢
    exact matched
  · unfold writesMatchSources
    refine matches_of (by rw [h.count]; exact same) pre 0 0 d.input h.goes
      (by rw [h.count, Nat.zero_add]; exact Nat.le_refl _) (fun m sa static kind => ?_)
      (more := h.e :: h.post) variants
    have small : m < (RowEvent.accesses d.events).length := by
      have := (List.getElem?_eq_some_iff.mp static).1
      rw [h.count]
      exact this
    have left := h.kept.left m sa small static kind
    rw [h.split] at left
    rw [Nat.zero_add]
    exact left

private theorem recorded {changed : Root → List Place → RefSupport → Bool} :
    matchRefRecords d.R.tc (d.R.val d.m d.f) d.m.store d.f.act changed
      (nodeCaptures d.context (d.R.val d.m d.f) d.f.act (h.start.storeBefore d.st.reach d.f.point d.m.store)
        d.input pre) d.events = true := by
  have here := d.here
  unfold attemptRealizes at here
  simp only [Bool.and_eq_true] at here
  have sources := here.1.1.2
  rw [h.split, h.count] at sources
  have same : ∀ i, i ≤ (nodeAccesses d.widths d.context d.input pre).length →
      snap d i = h.start.storeBefore d.st.reach d.f.point d.m.store i :=
    fun i le => (h.kept.same i le).symm
  have folds := (sources_of pre ⟨d.input, 0, 0, []⟩ h.goes same (by
    simp only [Nat.zero_add]
    exact Nat.le_refl _) sources).2
  have captures : nodeCaptures d.context (d.R.val d.m d.f) d.f.act (snap d) d.input pre =
      nodeCaptures d.context (d.R.val d.m d.f) d.f.act (h.start.storeBefore d.st.reach d.f.point d.m.store)
        d.input pre := by
    unfold nodeCaptures capturesThrough
    rw [folds]
  rw [← captures]
  obtain ⟨more, eq⟩ := captures_first (c := d.context) (val := d.R.val d.m d.f) (act := d.f.act)
    (before := snap d) pre (h.e :: h.post) d.input
  have follow := h.kept.follow
  rw [h.split, eq] at follow
  refine match_of_follow d.events _ more ?_ follow
  rw [h.kept.roots, nodeBinds_names, ← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act (snap d) d.input pre,
    List.map_map]
  rfl

include h in
theorem begins_nothing : ({ d.node with evs := pre } : Node Ty).beginsAtomic = false := by
  refine List.any_eq_false.mpr fun x mem begins => ?_
  have goes := h.goes x mem
  cases x <;> first | (simp at begins; done) | simp [Ev.endsStep] at goes

/-- Between the accesses of the row that stands for the cut the values of the
frozen objects fit the types their handles name: up to `N` it has the stores of
the row itself, and later accesses write argument temporaries. -/
theorem contents {row : Row P} {s : Store} {es : List RowEvent}
    (path : RowPrefix d.st.reach h.start d.m.store row s es) :
    FrozenFits d.R.tc (d.R.rootTy d.st.frames s) s := by
  have early : ∀ {row : Row P} {s : Store} {es : List RowEvent}, RowPrefix d.st.reach h.start d.m.store row s es →
      (RowEvent.accesses es).length ≤ h.N → FrozenFits d.R.tc (d.R.rootTy d.st.frames s) s :=
    fun path le => d.reached.known.frozen.2 _ _ _ d.running _ _
      ((h.kept.same _ le).symm.trans patd.storeBefore)
  have within : ∀ {row : Row P} {s : Store} {es : List RowEvent}, RowPrefix d.st.reach h.start d.m.store row s es →
      (RowEvent.accesses es).length ≤ (RowEvent.accesses h.events).length →
      FrozenFits d.R.tc (d.R.rootTy d.st.frames s) s := by
    intro row s es path
    induction path with
    | entry => exact fun _ => early .entry (Nat.zero_le _)
    | @step row s acc a added next t path move ih =>
      intro le
      have count := count_step acc move
      by_cases low : (RowEvent.accesses (acc ++ added)).length ≤ h.N
      · exact early (.step path move) low
      obtain ⟨rest, eq⟩ := RowPrefix.prefix_of_le d.f.point (.step path move) h.path le
      obtain ⟨v, tail, starts⟩ := move.starts
      rw [starts, List.append_assoc, List.cons_append] at eq
      obtain ⟨sa, u, static, _, matched, _⟩ := h.access eq.symm
      obtain ⟨j, rfl⟩ := h.late _ sa (by omega) static
      have at_ : a.place = Place.binding d.f.act (tempName "arg" j) := PlaceReads.at_binding matched rfl
      have machine : machineName (tempName "arg" j) = true := Creation.argument_machine j
      have plain : ∀ y ∈ [tempName "arg" j], d.b.isRef y = false := by
        intro y hy
        rw [List.mem_singleton.mp hy]
        cases ref : d.b.isRef (tempName "arg" j) with
        | false => rfl
        | true =>
          obtain ⟨t, decl⟩ := RowOperands.isRef_decl ref
          have user := Creation.declared_name (names_formed (d := d)) d.body decl
          rw [machine] at user
          cases user
      have same : ∀ R, EventCut.Off d [tempName "arg" j] R → t.root? R = s.root? R := fun R off =>
        RowOperands.advance_root move R fun _ eq =>
          off _ (List.mem_singleton_self _) (eq.symm.trans (congrArg Place.root at_))
      refine RowEdit.fits_moved (RowEdit.advance_frozen move) (fun r typed => same r fun y hy eq => ?_)
        (EventCut.types_since plain same) (ih (by omega))
      rw [eq, List.mem_singleton.mp hy] at typed
      obtain ⟨T, ty⟩ := Option.isSome_iff_exists.mp typed
      have user := Creation.declared_name (names_formed (d := d)) d.body (own_of_type ty)
      rw [machine] at user
      cases user
  by_cases le : (RowEvent.accesses es).length ≤ (RowEvent.accesses h.events).length
  · exact within path le
  exfalso
  obtain ⟨k, more⟩ : ∃ k, (RowEvent.accesses es).length = (RowEvent.accesses h.events).length + (k + 1) :=
    ⟨(RowEvent.accesses es).length - (RowEvent.accesses h.events).length - 1, by omega⟩
  have there := h.path.beforeAccess d.f.point (k + 1)
  have here := path.beforeAccess d.f.point 0
  rw [Nat.add_zero, more, there] at here
  simp only [Row.beforeAccess, execRow, RowResult.ok.injEq] at here
  have same := congrArg (fun l => (RowEvent.accesses l).length) here.2.1
  omega

/-- The row that makes the accesses made at the boundary and ends there. -/
@[reducible] def row : RowContext C P Ty where
  R := d.R
  m := d.m
  strand := d.strand
  st := d.st
  f := d.f
  fn := d.fn
  j := d.j
  b := d.b
  whole := d.node
  node := { d.node with evs := pre }
  input := d.input
  output := d.after pre
  start := h.start
  store := d.store
  events := d.events
  ctl := .goto d.f.point
  reached := d.reached
  running := d.running
  point := d.point
  body := d.body
  atWhole := d.atNode
  within := ⟨h.e :: h.post, h.split.symm⟩
  state := d.state
  leaves := rfl
  result := path_runs h.path
  compared := h.compared
  records := by
    refine ⟨?_, h.recorded⟩
    have quiet := h.begins_nothing
    unfold atomicBindingRecorded
    split
    · rename_i eq
      dsimp only at eq
      rw [eq] at quiet
      simp [Node.beginsAtomic] at quiet
    · rfl
  claims := fun a v mem claim => by
    rw [made_claimless (d := d) (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)] at claim
    cases claim
  apart := fun _ _ _ _ _ _ _ saved uses root =>
    OpenBelow.entry_apart d.reached d.running d.point d.body saved (uses.imp (·.2) id) root
  begun := fun begins => by rw [h.begins_nothing] at begins; cases begins
  agrees := d.agrees
  shared := d.shared
  history := d.history
  contents := h.contents

/-! ## From the row that stands for a cut to the cut -/

include h in
/-- The row that stands for the cut is sound at its end: the induction over a
row's events (`RowBoundary.boundary_sound`) speaks of it. -/
theorem sound : RowBoundary.BoundarySound h.row pre d.store d.events := by
  have last : EndShaped h.row := by
    refine .inl ⟨by simp [boundaryHoles, Control.pendingDest], ?_⟩
    change pre.length < d.node.evs.length
    rw [h.split, List.length_append, List.length_cons]
    omega
  exact RowBoundary.boundary_sound h.row (EntryKeys.entryKeySetsHeld h.row) last _ pre d.store d.events rfl
    h.row.finalBoundary

/-- The analysis's state at the end of the row that stands for the cut is the
cut's. -/
theorem state : (h.row.captures pre).input = d.after pre := (h.row.capturePositions pre).2.2.1

theorem no_holes : boundaryHoles h.row pre = [] := by simp [boundaryHoles, Control.pendingDest]

include h in
/-- The entry bindings pass places outside the activation. -/
theorem outside : passedRefsOutside d.store d.f.act = true := by
  obtain ⟨_, _, formed⟩ := rowPrefixReferences C P Ty h.row (rowPrefixBindings C P Ty h.row).1
  exact (Bool.and_eq_true_iff.mp
    (show (passedRefsOutside d.store d.f.act && rangesWellFormed d.store) = true from formed)).1

include h in
/-- Its store holds range references whose elements are slots of their bases. -/
theorem ranges : rangesWellFormed d.store = true := by
  obtain ⟨_, _, formed⟩ := rowPrefixReferences C P Ty h.row (rowPrefixBindings C P Ty h.row).1
  exact (Bool.and_eq_true_iff.mp
    (show (passedRefsOutside d.store d.f.act && rangesWellFormed d.store) = true from formed)).2

include h in
/-- What the row that stands for the cut has at its end, the cut has. -/
theorem boundary : d.Boundary pre := by
  have sound := h.sound
  have holes := h.no_holes
  have state := h.state
  obtain ⟨live, entries, opened⟩ := sound.shaped
  rw [holes] at live entries
  rw [state] at live
  refine ⟨live, entries, fun x t q binder decl state_ => ?_, fun g mem valid => ?_⟩
  · have old := opened x t q binder decl state_
    rw [holes] at old
    exact old
  · rcases sound.selected g (by rw [state]; exact mem) valid with
      ⟨w, selected, ⟨keysLive, _⟩, fit, slots⟩ | ⟨held, frozen, ⟨keysLive, _⟩, fit⟩
    · exact .inl ⟨w, selectedIn_iff.mpr ⟨selected.root, selected.places, selected.member, selected.selection,
        selected.existsAt, selected.valid, selected.typed, fit h.begins_nothing⟩,
        selected.2.1, selected.2.2, keysLive, slots⟩
    · obtain ⟨z, eq, into⟩ := RowBinding.frozen_start frozen.inside
      have sibs := RowBinding.stored_sibs (ks := held.selectors) h.ranges (by rw [← eq]; exact frozen.root)
      refine .inr ⟨held, frozen.root, frozen.inside, frozen.ref, fun q hq => ⟨?_, ?_⟩, fit, keysLive⟩
      · rw [eq] at hq
        exact (ov_place_frozen sibs (by cases z <;> exact hq)).trans into
      · exact List.all_eq_true.mp frozen.existsAt q hq

/-! ## A valid reference's places hold values -/

omit [DecidableEq Ty] in
/-- A part of a type, or a descriptor word, at or under a typed place that fits
fits too, where what is above it holds values. -/
theorem fits_under {tc : TypeCells Ty} (law : LawfulCells tc) {s : Store} {rt : Root → Option Ty} {a q : Place} {T : Ty}
    (fit : holdsFitExcept tc s T a [] = true) (ta : RowEdit.addressTy tc s rt a = some T) (cover : a.covers q = true)
    (placed : RowEdit.Placed tc s rt q)
    (above : ∀ n, n < q.path.length → s.holds ⟨q.root, q.path.take n⟩ = true)
    (occ : s.holds q = true ∨ slotFilled tc s rt q = true) :
    ∃ v, RowFormedStep.PlaceAt tc s rt v q ∧ holdsFitExcept tc s v q [] = true := by
  rcases placed with ⟨u, tq⟩ | word
  · exact ⟨u, .inl tq, RowHeldFit.project law fit ta tq cover above occ⟩
  -- a descriptor word is a part of the value its storage holds
  have atWord := word
  obtain ⟨z, ws, t, rfl, path, base⟩ := wordPos_iff.mp word
  have cover' : a.covers z = true := by
    rcases RowEdit.word_over path base (.inl ⟨T, ta⟩) cover with over | rfl
    · exact over
    · have none := RowHeldFit.word_covers_none atWord ta
      rw [ov_covers_refl] at none
      cases none
  have upTo : ∀ n, n ≤ z.path.length → s.holds ⟨z.root, z.path.take n⟩ = true := by
    intro n le
    have held := above n (by
      have := List.length_pos_iff.mpr (wordPath_ne path)
      simp only [Place.below, List.length_append]
      omega)
    rwa [show (z.below ws).path.take n = z.path.take n from List.take_append_of_le_length le] at held
  have here : s.holds z = true := by
    have held := upTo z.path.length (Nat.le_refl _)
    rwa [List.take_length] at held
  exact ⟨_, .inr ⟨rfl, atWord⟩, RowHeldFit.word_fit law path (RowHeldFit.project law fit ta base cover'
    (fun n lt => upTo n (Nat.le_of_lt lt)) (.inl here))⟩

/-- The places a typed reference selects, and a range's base, lie outside the
activation together: a range's elements are its base's. -/
theorem all_outside {tc : TypeCells Ty} {u : Store} {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    {g : Holder Ty} {held : Held} {ts : List Place} {q : Place} (targets : held.targets = some ts)
    (qualified : held.qualified tc u rt b g = true) (mem : q ∈ ts) (out : outsideAct act q = true) :
    (ts.all (outsideAct act) && held.base.all (fun b => outsideAct act b.toPlace)) = true := by
  cases held with
  | owned v => cases targets
  | ref p ks =>
    obtain rfl := Option.some.inj targets
    rw [List.mem_singleton] at mem
    subst mem
    simp [Held.base, out]
  | range base es ks =>
    obtain rfl := Option.some.inj targets
    obtain ⟨t, z, _, sel, placed⟩ := qualified_placed qualified
    obtain rfl : Sel.elems base es = z := Option.some.inj sel
    simp only [selectionPlaced_elems, RowEdit.selectionTyped, Bool.and_eq_true] at placed
    have ok := placed.2
    simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    have root : ∀ y ∈ es, y.root = base.root := fun y hy => by rw [ok.1 y hy]; rfl
    have same : ∀ {y z : Place}, y.root = z.root → outsideAct act y = outsideAct act z := by
      intro y z eq
      unfold outsideAct
      rw [eq]
    have outBase : outsideAct act base.toPlace = true := (same (root q mem)).symm.trans out
    simp only [Held.base, Option.all_some, outBase, Bool.and_true, List.all_eq_true]
    exact fun y hy => (same (root y hy)).trans outBase

include h in
/-- A reached entry target has at the cut the type its fit there is of. -/
theorem entry_at {l : Place}
    (mem : l ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ t, holdsFitExcept d.R.tc d.store t l [] = true ∧
      placeTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) t l = true := by
  have before := RowFormedStep.before_none h.no_holes h.row.finalBoundary h.begins_nothing h.sound.shaped
  exact RowFormedStep.entry_at before mem

include h in
/-- The state of the statement open on entry has at the cut the type its fit
there is of. -/
theorem open_at {l : Place} (mem : l ∈ (d.b.openState d.j d.m.store d.f.act).toList) :
    ∃ t o, l = ⟨.state o, []⟩ ∧ d.R.rootTy d.st.frames d.store l.root = some t ∧
      holdsFitExcept d.R.tc d.store t l [] = true := by
  have before := RowFormedStep.before_none h.no_holes h.row.finalBoundary h.begins_nothing h.sound.shaped
  exact RowFormedStep.open_at before mem

include h in
/-- What `RowPart.Boundary` says of each place a valid reference selects: it
exists, and it holds a value in a frozen object's or is a part of a type `v` or a word (`PlaceAt`). In a live binding, at
or under a reached entry target or the open state, or in a constant it fits
`v`. Elsewhere outside the activation it fits `v` but at the reached entry
targets and the open state that lie strictly below it. A slot is filled
besides, where its storage's shape leaves it open. -/
theorem holder_fit (B : d.Boundary pre) {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none)
    {held : Held} {ts : List Place} (stored : d.store.root? (.binding d.f.act g.name) = some held)
    (targets : held.targets = some ts) {q : Place} (hq : q ∈ ts) :
    d.store.placeExists q = true ∧ (q.root.isFrozen = true ∧ d.store.holds q = true ∨
      ∃ v, RowFormedStep.PlaceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) v q ∧
        (holdsFitExcept d.R.tc d.store v q [] = true ∨
          outsideAct d.f.act q = true ∧ (∀ c, q.root ≠ .constant c) ∧
            (∀ l ∈ rowEntryTargets d.m.store d.b d.f.act d.j, l.covers q = false) ∧
            holdsFitExcept d.R.tc d.store v q (rowEntryTargets d.m.store d.b d.f.act d.j) = true)) := by
  rcases B.held g mem valid with
    ⟨w, selected, qualified, _, _, slots⟩ | ⟨held', root, inside, ref, present, fits, _⟩
  rotate_left
  · have same : held' = held := Option.some.inj (root.symm.trans stored)
    subst same
    have hq' : q ∈ held'.targets.getD [] := by rw [targets]; exact hq
    refine ⟨(present q hq').2, .inl ⟨(present q hq').1, ?_⟩⟩
    obtain ⟨t, decl⟩ := RowOperands.isRef_decl ref
    obtain ⟨z, eq, _⟩ := RowBinding.frozen_start inside
    have chosen : held'.sel? = some z := by rw [eq]; cases z <;> rfl
    unfold heldFits at fits
    simp only [decl, chosen, Bool.and_eq_true] at fits
    obtain ⟨v, _, each⟩ := RowFormedStep.selFits_iff.mp fits.1
    exact RowHeldFit.holds_of_fit (each q (by rw [eq] at hq'; cases z <;> exact hq')) rfl
  obtain ⟨root, places, _, _, exist, _, _, outFit⟩ := selectedIn_iff.mp selected
  obtain rfl : held = w.held := Option.some.inj (stored.symm.trans root)
  obtain rfl : ts = w.targets := Option.some.inj (targets.symm.trans places)
  have there := List.all_eq_true.mp exist q hq
  refine ⟨there, .inr ?_⟩
  have placed := (RowEditAccess.targets_typed (h := g) places qualified).1 q hq
  have above := RowHeldFit.ancestors there
  have law : LawfulCells d.R.tc := by
    have all := d.reached.1
    unfold RealizesProgram at all
    exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have value : ∀ {t : Ty} {p : Place}, holdsFitExcept d.R.tc d.store t p [] = true → d.store.holds p = true :=
    fun fit => RowHeldFit.holds_of_fit fit rfl
  have under : ∀ {a : Place} {T : Ty}, holdsFitExcept d.R.tc d.store T a [] = true →
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) a = some T → a.covers q = true →
      (d.store.holds q = true ∨ slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true) →
      ∃ v, RowFormedStep.PlaceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) v q ∧
        holdsFitExcept d.R.tc d.store v q [] = true :=
    fun fit ta cover occ => fits_under law fit ta cover placed above occ
  have whole : ∀ {r : Root} {T : Ty}, d.R.rootTy d.st.frames d.store r = some T →
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) ⟨r, []⟩ = some T := by
    intro r T ty
    simp [RowEdit.addressTy, ty, RowEdit.route]
  have inside : ∀ {P : Prop}, (∃ v, RowFormedStep.PlaceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) v q ∧
      holdsFitExcept d.R.tc d.store v q [] = true) →
      ∃ v, RowFormedStep.PlaceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) v q ∧
        (holdsFitExcept d.R.tc d.store v q [] = true ∨ P ∧ (∀ c, q.root ≠ .constant c) ∧
          (∀ l ∈ rowEntryTargets d.m.store d.b d.f.act d.j, l.covers q = false) ∧
          holdsFitExcept d.R.tc d.store v q (rowEntryTargets d.m.store d.b d.f.act d.j) = true) :=
    fun ⟨v, here, fit⟩ => ⟨v, here, .inl fit⟩
  obtain ⟨T, hT⟩ := placed.rooted
  have unfrozen : q.root.isFrozen = false := Realized.unfrozen_of_type hT
  cases out : outsideAct d.f.act q with
  | false =>
    obtain ⟨x, hroot⟩ : ∃ x, q.root = .binding d.f.act x := by
      unfold outsideAct at out
      cases hr : q.root with
      | binding a x =>
        simp only [hr, bne_eq_false_iff_eq] at out
        exact ⟨x, by rw [out]⟩
      | _ => simp [hr] at out
    rw [hroot] at hT
    have declared : d.b.decl? x = some (T, .own) := RowHeldFit.own_of_typed h.row (s := d.store) (x := x) hT
    have mem' : g ∈ (h.row.captures pre).input.holders := by rw [h.state]; exact mem
    obtain ⟨w', selected', _⟩ := h.sound.holds h.row.finalBoundary mem' valid
    have same : w'.held = w.held := Option.some.inj (selected'.root.symm.trans root)
    have targets' : w'.targets = w.targets := by
      have here := selected'.places
      rw [same] at here
      exact Option.some.inj (here.symm.trans places)
    have good := RowEdit.prefix_good (d := h.row.toRowRun) (List.prefix_refl pre)
    have resolved := (good.holders.paths g mem' w'.loc selected'.member).known
    have rooted := RowHeldFit.local_root h.outside resolved selected'.selection (by rw [targets']; exact hq) hroot
    have live := validRootsLiveAfterPrefix C P Ty d.R d.fn d.j d.b d.node d.input pre (h.e :: h.post) d.reached.1.1
      d.reached.1.2.1 d.body d.atNode d.state h.split g mem valid w'.loc selected'.member x rooted
      (by simp [Body.isOwn, declared])
    have fit := B.live
    unfold liveFit at fit
    have fit := List.all_eq_true.mp fit x live
    simp only [declared] at fit
    exact inside (under (a := Place.binding d.f.act x) fit (whole hT) (ov_covers_iff.mpr ⟨hroot, List.nil_prefix⟩)
      (.inr (slots q hq (.inl out))))
  | true =>
    -- what the reference's own type says of the place, but at the reached entry targets
    obtain ⟨t, sel, decl, chosen, typed⟩ := qualified_placed qualified
    have same : w.targets = sel.places :=
      Option.some.inj (places.symm.trans (RowFormedStep.held_parts chosen).1)
    have fits := outFit (all_outside places qualified hq out)
    unfold heldFits at fits
    simp only [decl, chosen, Bool.and_eq_true] at fits
    obtain ⟨v, hv, each⟩ := RowFormedStep.selFits_iff.mp fits.1
    obtain ⟨v', hv', at_⟩ := RowFormedStep.placed_places typed
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    have fit := each q (by rw [← same]; exact hq)
    have at_ := at_ q (by rw [← same]; exact hq)
    have occ : d.store.holds q = true ∨
        slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true := by
      by_cases reached : ∃ l ∈ rowEntryTargets d.m.store d.b d.f.act d.j, l.covers q = true
      · obtain ⟨l, among, cover⟩ := reached
        by_cases eq : l = q
        · subst eq
          rcases List.mem_append.mp among with entry | opened
          · obtain ⟨_, fit, _⟩ := h.entry_at entry
            exact .inl (value fit)
          · obtain ⟨_, _, _, _, fit⟩ := h.open_at opened
            exact .inl (value fit)
        · exact .inr (slots q hq (.inr ⟨l, among, cover, eq⟩))
      · refine .inl (RowHeldFit.holds_of_fit fit (Bool.eq_false_iff.mpr fun exempt => ?_))
        obtain ⟨l, among, cover⟩ := RowHeldFit.covers_of_exempt exempt
        exact reached ⟨l, among, cover⟩
    by_cases const : ∃ c, q.root = .constant c
    · obtain ⟨c, hc⟩ := const
      rw [hc] at hT
      exact inside (under (d.constant_fit hT) (whole hT) (ov_covers_iff.mpr ⟨hc, List.nil_prefix⟩) occ)
    by_cases reached : ∃ l ∈ rowEntryTargets d.m.store d.b d.f.act d.j, l.covers q = true
    · obtain ⟨l, among, cover⟩ := reached
      rcases List.mem_append.mp among with entry | opened
      · obtain ⟨t, whole_, typed⟩ := h.entry_at entry
        have free : ∀ c, l.root ≠ .constant c := fun c hc => const ⟨c, (ov_covers_iff.mp cover).1.trans hc⟩
        rcases RowShape.placeAt_of_typed free
          (by rw [← (ov_covers_iff.mp cover).1]; exact unfrozen) typed with part | ⟨eq, atWord⟩
        · exact inside (under whole_ part cover occ)
        -- nothing a reference selects lies below a descriptor word
        by_cases same : l = q
        · subst same
          exact inside ⟨t, .inr ⟨eq, atWord⟩, whole_⟩
        exfalso
        rcases placed with ⟨u, tq⟩ | below
        · rw [RowHeldFit.word_covers_none atWord tq] at cover
          cases cover
        · obtain ⟨z, ws, t', rfl, path, base⟩ := wordPos_iff.mp below
          rcases RowEdit.word_over path base (.inr atWord) cover with over | eq
          · rw [RowHeldFit.word_covers_none atWord base] at over
            cases over
          · exact same eq
      · obtain ⟨t, o, rfl, ty, fit⟩ := h.open_at opened
        exact inside (under fit (whole ty) cover occ)
    · exact ⟨v, at_, .inr ⟨rfl, fun c hc => const ⟨c, hc⟩, fun l among =>
        Bool.eq_false_iff.mpr fun cover => reached ⟨l, among, cover⟩, fit⟩⟩

include h in
/-- So each such place holds a value. -/
theorem holds_value (B : d.Boundary pre) {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none)
    {held : Held} {ts : List Place} (stored : d.store.root? (.binding d.f.act g.name) = some held)
    (targets : held.targets = some ts) {q : Place} (hq : q ∈ ts) : d.store.holds q = true := by
  obtain ⟨_, ⟨_, full⟩ | ⟨_, _, fit | ⟨_, _, off, fit⟩⟩⟩ := h.holder_fit B mem valid stored targets hq
  · exact full
  · exact RowHeldFit.holds_of_fit fit rfl
  · refine RowHeldFit.holds_of_fit fit (Bool.eq_false_iff.mpr fun exempt => ?_)
    obtain ⟨l, among, cover⟩ := RowHeldFit.covers_of_exempt exempt
    rw [off l among] at cover
    cases cover

end Standing
end Standing
end CutRow

/-! ## The boundaries of every row -/

/-- A row completed or stuck holds at each boundary it reached what
`RowPart.Boundary` says. -/
theorem partBoundariesHold : PartBoundariesHold := by
  intro C P Ty _ _ d _ pre e post split row s acc path at_
  obtain ⟨standing⟩ := CutRow.standing_at (d := d.cut path) split at_
  exact standing.boundary

/-- Each place a valid reference selects at a boundary before an event holds a
value, by what `RowPart.Boundary` says there. -/
theorem RowPart.Boundary.holds_value {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}
    {pre post : List (Ev Ty)} {e : Ev Ty} (B : d.Boundary pre) (split : d.node.evs = pre ++ e :: post) (at_ : d.At pre)
    {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none) {held : Held} {ts : List Place}
    (stored : d.store.root? (.binding d.f.act g.name) = some held) (targets : held.targets = some ts) {q : Place}
    (hq : q ∈ ts) : d.store.holds q = true := by
  obtain ⟨standing⟩ := CutRow.standing_at split at_
  exact standing.holds_value B mem valid stored targets hq

end Kernel
