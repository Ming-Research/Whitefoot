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

The store of the row that stands for a cut differs from the cut's only in the
running activation's argument temporaries. No root with a type is one, so
nothing `Boundary` asks reads them (`Standing.boundary`).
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
    apply RowTail.findSome_congr
    intro g hg
    cases hb : (d.R.nodeOf g.point).bind (fun (fn, _) => d.R.prog[fn]?) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have eq : b.atomicBinders.find? (fun x => u.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) =
          b.atomicBinders.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) := by
        apply RowTail.find_congr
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

open AttemptsRealized RowOwners StrandLocal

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

omit [DecidableEq Ty] in
/-- A self-tail call is the last of a node's events before a boundary, as it is
of the node's but for scope exits. -/
theorem ends_first : ∀ (pre post : List (Ev Ty)), tailCallEnds (pre ++ post) = true → tailCallEnds pre = true
  | [], _, _ => rfl
  | x :: pre, post, h => by
    cases tail : x.isTailCall with
    | false =>
      rw [RowTail.tailCallEnds_cons tail]
      rw [List.cons_append] at h
      exact ends_first pre post (FirstAccess.ends_rest h tail)
    | true =>
      rw [RowTail.tailCallEnds_tail tail]
      rw [List.cons_append, RowTail.tailCallEnds_tail tail, List.all_append, Bool.and_eq_true] at h
      exact h.1

end Captures

section Standing
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A cut of a row at the boundary after the events `pre` of its node, before
the event `e`, with the row that stands for it (`Kept`), which ends there. -/
structure Standing (d : RowPart C P Ty) (pre : List (Ev Ty)) where
  e : Ev Ty
  post : List (Ev Ty)
  split : d.node.evs = pre ++ e :: post
  N : Nat
  loc : AllLocal d.widths d.context N 0 0 d.input pre
  low : N ≤ (nodeAccesses d.widths d.context d.input pre).length
  late : ∀ i sa, N ≤ i → (nodeAccesses d.widths d.context d.input pre)[i]? = some sa →
    ∃ j, sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩
  size : d.made = (nodeAccesses d.widths d.context d.input pre).length
  start : Row P
  store : Store
  events : List RowEvent
  path : RowPrefix d.st.reach start d.m.store (.finish (.goto d.f.point)) store events
  kept : Kept d pre N d.store d.events start store events

/-- Every boundary of the row before an event has such a row. -/
theorem standing_at {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post)
    (at_ : d.At pre) : Nonempty (Standing d pre) := by
  have formed := d.formed
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true, and_assoc] at formed
  obtain ⟨inner, _, ends, _⟩ := formed
  rw [split] at ends
  have goes : ∀ x ∈ pre, x.endsStep = false := by
    intro x mem
    have inside : x ∈ d.node.evs.dropLast := by
      rw [split, List.dropLast_append_of_ne_nil (by simp)]
      exact List.mem_append_left _ mem
    simpa using List.all_eq_true.mp inner x inside
  obtain ⟨N, loc, low, _, late⟩ := local_of (kw := d.widths) (c := d.context) pre 0 0 d.input goes (ends_first pre _ ends)
  have low : N ≤ (nodeAccesses d.widths d.context d.input pre).length := by rw [nodeAccesses]; omega
  have late : ∀ i sa, N ≤ i → (nodeAccesses d.widths d.context d.input pre)[i]? = some sa →
      ∃ j, sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none, none⟩ := fun i sa from_ => late i sa (by omega)
  have size : (RowEvent.accesses d.events).length = (nodeAccesses d.widths d.context d.input pre).length := at_.2
  obtain ⟨start, store, events, path, kept⟩ :=
    kept_at split loc low late d.path (by omega) (by omega) (.finish (.goto d.f.point))
  exact ⟨⟨e, post, split, N, loc, low, late, at_.2, start, store, events, path, kept⟩⟩

namespace Standing
variable {d : RowPart C P Ty} {pre : List (Ev Ty)} (h : Standing d pre)

include h in
theorem goes {x : Ev Ty} (mem : x ∈ pre) : x.endsStep = false := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  exact h.loc.at_.1

include h in
theorem plain {x : Ev Ty} (mem : x ∈ pre) : x.isTransfer = false := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  exact h.loc.at_.plain

theorem count : (RowEvent.accesses h.events).length = (nodeAccesses d.widths d.context d.input pre).length := by
  rw [h.kept.accesses]
  exact h.size

/-- An access of the row that stands for the cut, with its node's. -/
theorem access {p q : List RowEvent} {a : Access} {v : Option Held} (eq : h.events = p ++ .access a v :: q) :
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

/-- It makes no claim: each of its accesses is one the cut made. -/
theorem claimless {a : Access} {v : Option Held} (mem : RowEvent.access a v ∈ h.events) : a.claim = false := by
  refine made_claimless (d := d) ?_
  rw [← h.kept.accesses]
  exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩

include h in
/-- No event before the boundary marks an in-place update's target. -/
theorem unmarked {i : Nat} {sa : SAccess Ty} (at_ : (nodeAccesses d.widths d.context d.input pre)[i]? = some sa) :
    sa.updateTarget = false := by
  obtain ⟨p1, x, p2, left, right, parts, inside, _⟩ := nodeAccesses_at d.widths d.context pre 0 d.input i sa at_
  refine unmarked_event (h.goes (x := x) (by rw [parts]; simp)) sa (by rw [inside]; simp)

private theorem compared : rowCompared d.context d.R.prog d.R.nodeOf d.st.frames (d.R.val d.m d.f) d.m.store d.f.act
    (h.start.storeBefore d.st.reach d.f.point d.m.store) d.input pre h.events (.goto d.f.point : Control P) = true := by
  have here := d.here
  unfold attemptRealizes at here
  simp only [Bool.and_eq_true] at here
  have same : ∀ i, i ≤ h.N → snap d i = h.start.storeBefore d.st.reach d.f.point d.m.store i :=
    fun i le => (h.kept.same i le).symm
  have size := h.size
  have sources := here.1.1.2
  rw [h.split] at sources
  have formations := (sources_of pre ⟨d.input, 0, 0, []⟩ h.loc same (by
    simp only [Nat.zero_add]
    exact Nat.le_of_eq size.symm) sources).1
  have variants := d.variants
  rw [h.split] at variants
  unfold rowCompared
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, formations⟩, ?_⟩
  · refine held_of h.events [] _ fun p a v q eq sa static => ?_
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
    refine matches_of same (by rw [h.count]; exact h.low) pre 0 0 d.input h.loc
      (by rw [h.count, Nat.zero_add]; exact Nat.le_refl _) (fun m sa static kind => ?_)
      (more := h.e :: h.post) (by rw [h.kept.accesses]; exact variants)
    have small : m < (RowEvent.accesses d.events).length := by
      have := (List.getElem?_eq_some_iff.mp static).1
      have size : (RowEvent.accesses d.events).length = _ := size
      rw [size]
      exact this
    have left := h.kept.left m sa small static kind
    rw [h.split] at left
    rw [h.kept.accesses, Nat.zero_add]
    exact left

/-- The references the node forms before the boundary, in order, are those the
records bind. -/
theorem names : (((bindsOf d pre).take h.N).filterMap id) = pre.flatMap Ev.boundRefs := by
  rw [← nodeBinds_names (kw := d.widths) (c := d.context) pre 0 d.input]
  conv => rhs; rw [← List.take_append_drop h.N (nodeBinds d.widths d.context 0 d.input pre)]
  rw [List.filterMap_append]
  have none_ : ((bindsOf d pre).drop h.N).filterMap id = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun o mem => ?_
    cases o with
    | none => rfl
    | some y =>
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_drop] at at_
      exact absurd at_ (late_none h.split h.late (Nat.le_add_right _ _))
  rw [none_, List.append_nil]

private theorem recorded {transfer : Root → List Place → RefSupport → Bool} :
    matchRefRecords d.R.tc (d.R.val d.m d.f) d.m.store d.f.act transfer
      (nodeCaptures d.context (d.R.val d.m d.f) d.f.act (h.start.storeBefore d.st.reach d.f.point d.m.store)
        d.input pre) h.events = true := by
  have here := d.here
  unfold attemptRealizes at here
  simp only [Bool.and_eq_true] at here
  have sources := here.1.1.2
  rw [h.split] at sources
  have same : ∀ i, i ≤ h.N → snap d i = h.start.storeBefore d.st.reach d.f.point d.m.store i :=
    fun i le => (h.kept.same i le).symm
  have size := h.size
  have folds := (sources_of pre ⟨d.input, 0, 0, []⟩ h.loc same (by
    simp only [Nat.zero_add]
    exact Nat.le_of_eq size.symm) sources).2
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
  refine match_of_follow h.events _ more ?_ follow
  rw [h.kept.roots, h.names, ← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act (snap d) d.input pre,
    List.map_map]
  rfl

private theorem unprepared {i : Nat} {ts : List Place} {support : RefSupport}
    (mem : RowEvent.refBind (.binding d.f.act (tempName "arg" i)) ts support ∈ h.events) : False := by
  have bound : Root.binding d.f.act (tempName "arg" i) ∈ boundRoots h.events :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  rw [h.kept.roots, h.names] at bound
  obtain ⟨y, formed, eq⟩ := List.mem_map.mp bound
  obtain ⟨x, inside, names_⟩ := List.mem_flatMap.mp formed
  have user := bound_name (post := h.e :: h.post) h.split inside names_
  have same : y = tempName "arg" i := (Root.binding.inj eq).2
  rw [same, Creation.argument_machine] at user
  cases user

include h in
theorem begins_nothing : ({ d.node with evs := pre } : Node Ty).beginsAtomic = false := by
  refine List.any_eq_false.mpr fun x mem begins => ?_
  have goes := h.goes mem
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
      ((h.kept.same _ le).symm.trans path.storeBefore)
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
          obtain ⟨t, decl⟩ := RowTail.isRef_decl ref
          have user := Creation.declared_name (names_formed (d := d)) d.body decl
          rw [machine] at user
          cases user
      have same : ∀ R, EventCut.Off d [tempName "arg" j] R → t.root? R = s.root? R := fun R off =>
        RowTail.advance_root move R fun _ eq =>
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
  store := h.store
  events := h.events
  ctl := .goto d.f.point
  reached := d.reached
  running := d.running
  point := d.point
  body := d.body
  atWhole := d.atNode
  within := ⟨h.e :: h.post, h.split.symm⟩
  ordinary := List.any_eq_false.mpr fun _ mem => Bool.eq_false_iff.mp (h.plain mem)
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
  claims := fun a v mem claim => by rw [h.claimless mem] at claim; cases claim
  prepared := fun _ _ _ mem => (h.unprepared mem).elim
  apart := fun _ _ _ _ _ _ _ saved uses root =>
    OpenBelow.entry_apart d.reached d.running d.point d.body saved (uses.imp (·.2) id) root
  begun := fun begins => by rw [h.begins_nothing] at begins; cases begins
  agrees := d.agrees
  shared := d.shared
  history := d.history
  contents := h.contents

/-! ## From the row that stands for a cut to the cut -/

/-- A root with a type is no argument temporary. -/
theorem _root_.Kernel.CutRow.typed_lasting (d : RowPart C P Ty) {u : Store} {r : Root}
    (ty : (d.R.rootTy d.st.frames u r).isSome = true) : Lasting d.f.act r := by
  rintro j rfl
  obtain ⟨t, ty⟩ := Option.isSome_iff_exists.mp ty
  have user := Creation.declared_name (names_formed (d := d)) d.body
    (own_of_type ty)
  rw [Creation.argument_machine] at user
  cases user

theorem named_lasting (d : RowPart C P Ty) {x : String} (user : machineName x = false) :
    Lasting d.f.act (.binding d.f.act x) := by
  intro j eq
  rw [(Root.binding.inj eq).2, Creation.argument_machine] at user
  cases user

theorem entry_lasting (act : ActId) (x : String) : Lasting act (.binding act (entryName x)) := by
  intro j eq
  exact entry_ne_argument x j (Root.binding.inj eq).2

/-- A place whose value is a live key set lies under a root with the cut's
value. -/
theorem backed {q : Place} (live : selectorBacked (h.store.get? q) = true) : h.store.get? q = d.store.get? q := by
  rcases h.kept.units q.root with same | unit
  · exact RowTail.get_congr same
  · obtain ⟨r, path⟩ := q
    dsimp only at unit
    exfalso
    unfold Store.get? at live
    dsimp only at live
    rw [unit] at live
    cases path <;> simp [selectorBacked, Owned.at?] at live

theorem keys {held : Held} (live : selectorRootsLive h.store held = true) :
    ∀ q ∈ held.selectors, h.store.get? q = d.store.get? q :=
  fun q mem => h.backed (List.all_eq_true.mp live q mem)

/-- The declared types of the roots are the same. -/
theorem types : d.R.rootTy d.st.frames h.store = d.R.rootTy d.st.frames d.store := by
  refine RowTail.rootTy_agree h.row fun r off => h.kept.stores.root r fun j eq => ?_
  exact off (tempName "arg" j) (.inr ⟨j, rfl⟩) eq

theorem typed_same {r : Root} (ty : (d.R.rootTy d.st.frames d.store r).isSome = true) :
    h.store.root? r = d.store.root? r := h.kept.stores.root r (typed_lasting d ty)

omit [DecidableEq Ty] in
/-- The root of a selected place has a type. -/
theorem placed_root {u : Store} {rt : Root → Option Ty} {tc : TypeCells Ty} {q : Place}
    (placed : RowEdit.Placed tc u rt q) : (rt q.root).isSome = true := by
  obtain ⟨T, root⟩ := placed.rooted
  rw [root]
  rfl

omit [DecidableEq Ty] in
/-- A place with an address has a root with a type. -/
theorem address_root {u : Store} {rt : Root → Option Ty} {tc : TypeCells Ty} {q : Place} {t : Ty}
    (ty : RowEdit.addressTy tc u rt q = some t) : (rt q.root).isSome = true := by
  unfold RowEdit.addressTy at ty
  obtain ⟨t', root, _⟩ := Option.bind_eq_some_iff.mp ty
  rw [root]
  rfl

/-- A slot the row that stands for the cut counts filled the cut does. -/
theorem filled {q : Place}
    (old : slotFilled d.R.tc h.store (d.R.rootTy d.st.frames h.store) q = true) :
    slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true := by
  rw [h.types] at old
  exact (SlotFilled.slotFilled_eq (fun _ ty => h.typed_same ty) q).symm.trans old

include h in
/-- The row that stands for the cut is sound at its end: the induction over a
row's events (`RowBoundary.boundary_sound`) speaks of it. -/
theorem sound : RowBoundary.BoundarySound h.row pre h.store h.events := by
  have last : EndShaped h.row := by
    refine .inl ⟨by simp [boundaryHoles, Control.pendingDest], ?_⟩
    change pre.length < d.node.evs.length
    rw [h.split, List.length_append, List.length_cons]
    omega
  exact RowBoundary.boundary_sound h.row (EntryKeys.entryKeySetsHeld h.row) last _ pre h.store h.events rfl
    h.row.finalBoundary

/-- The analysis's state at the end of the row that stands for the cut is the
cut's. -/
theorem state : (h.row.captures pre).input = d.after pre := (h.row.capturePositions pre).2.2.1

theorem no_holes : boundaryHoles h.row pre = [] := by simp [boundaryHoles, Control.pendingDest]

/-- Entry bindings and argument temporaries of the row that stands for the cut
pass places outside the activation. -/
theorem outside : passedRefsOutside h.store d.f.act = true := by
  obtain ⟨_, _, formed⟩ := rowPrefixReferences C P Ty h.row (rowPrefixBindings C P Ty h.row).1
  exact (Bool.and_eq_true_iff.mp
    (show (passedRefsOutside h.store d.f.act && rangesWellFormed h.store) = true from formed)).1

include h in
/-- Its store holds range references whose elements are slots of their bases. -/
theorem ranges : rangesWellFormed h.store = true := by
  obtain ⟨_, _, formed⟩ := rowPrefixReferences C P Ty h.row (rowPrefixBindings C P Ty h.row).1
  exact (Bool.and_eq_true_iff.mp
    (show (passedRefsOutside h.store d.f.act && rangesWellFormed h.store) = true from formed)).2

include h in
/-- What the row that stands for the cut has at its end, the cut has. -/
theorem boundary (ordinary : d.node.transfers = false) : d.Boundary pre := by
  have sound := h.sound
  have holes := h.no_holes
  have state := h.state
  obtain ⟨live, entries, opened⟩ := sound.shaped
  rw [holes] at live entries
  rw [state] at live
  have inv := d.inv ordinary ⟨h.e :: h.post, h.split.symm⟩
  have same := h.kept.stores
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← live]
    refine (liveFit_congr same fun x mem => ?_).symm
    obtain ⟨t, decl⟩ := RowEditEvents.isOwn_decl (inv.own x mem)
    exact named_lasting d (Creation.declared_name (names_formed (d := d)) d.body decl)
  · have outside := h.outside
    unfold entryTargetsFit at entries ⊢
    refine List.all_eq_true.mpr fun ⟨x, t, mode⟩ param => ?_
    have old := List.all_eq_true.mp entries _ param
    dsimp only at old ⊢
    have root := same.root _ (entry_lasting d.f.act x)
    have sel : rootSel h.store d.f.act (.refParam x) = rootSel d.store d.f.act (.refParam x) := by
      simp only [rootSel, root]
    rw [sel] at old
    cases found : rootSel d.store d.f.act (.refParam x) with
    | none => rw [found] at old; exact old
    | some z =>
      rw [found] at old
      have fit : selFitsExcept d.R.tc h.store [] t (some z) = selFitsExcept d.R.tc d.store [] t (some z) := by
        refine selFitsExcept_same fun q mem => same.get? q.path fun j eq => ?_
        rw [← sel] at found
        simp only [rootSel] at found
        cases held : h.store.root? (.binding d.f.act (entryName x)) with
        | none => simp [held] at found
        | some v =>
          refine ov_entry_outside outside x held q ?_ _ eq
          cases v with
          | owned w => simp [held] at found
          | ref p ks =>
            simp only [held, Option.some.injEq] at found
            subst found
            simpa [Held.targets, Sel.places] using mem
          | range b es ks =>
            simp only [held, Option.some.injEq] at found
            subst found
            simpa [Held.targets, Sel.places] using mem
      rw [fit] at old
      exact old
  · intro x t q binder decl state_
    have old := opened x t q binder decl state_
    rw [holes] at old
    obtain ⟨o, rfl⟩ : ∃ o, q = ⟨.state o, []⟩ := by
      unfold Body.openState at state_
      rw [binder, Option.bind_some] at state_
      unfold boundState at state_
      split at state_
      · cases state_
        exact ⟨_, rfl⟩
      · cases state_
    rw [← old]
    exact (holdsFitExcept_congr same (fun j eq => by cases eq)).symm
  · intro g mem valid
    have own : ∀ {t : Ty} {m : BindMode}, d.b.decl? g.name = some (t, m) → Lasting d.f.act (.binding d.f.act g.name) :=
      fun decl => named_lasting d (RowTail.decl_not_machine h.row.toRowRun decl)
    rcases sound.selected g (by rw [state]; exact mem) valid with
      ⟨w, selected, ⟨keysLive, _⟩, fit, slots⟩ | ⟨held, frozen, ⟨keysLive, _⟩, fit⟩
    rotate_left
    · right
      obtain ⟨t, decl⟩ := RowTail.isRef_decl frozen.ref
      obtain ⟨z, eq, into⟩ := RowBinding.frozen_start frozen.inside
      have ranges : rangesWellFormed h.store = true := h.ranges
      have sibs := RowBinding.stored_sibs (ks := held.selectors) ranges (by rw [← eq]; exact frozen.root)
      have inside : ∀ q ∈ held.targets.getD [], q.root.isFrozen = true := by
        intro q hq
        rw [eq] at hq
        exact (ov_place_frozen sibs (by cases z <;> exact hq)).trans into
      have lasting : ∀ q ∈ held.targets.getD [], Lasting d.f.act q.root := by
        intro q hq j at_
        have frozen := inside q hq
        rw [at_] at frozen
        cases frozen
      refine ⟨held, (same.root _ (own decl)).symm.trans frozen.root, frozen.inside, frozen.ref, fun q hq =>
        ⟨inside q hq, ?_⟩, ?_, ?_⟩
      · rw [← same.placeExists q.path (lasting q hq)]
        exact List.all_eq_true.mp frozen.existsAt q hq
      · refine (heldFits_same (fun sel some_ q hq => ?_) (h.keys keysLive)).symm.trans fit
        refine RowTail.get_congr (same.root _ (lasting q ?_))
        have here : z = sel := by
          rw [eq] at some_
          cases z <;> exact Option.some.inj some_
        rw [eq, here]
        cases sel <;> exact hq
      · refine List.all_eq_true.mpr fun q hq => ?_
        rw [← h.keys keysLive q hq]
        exact List.all_eq_true.mp keysLive q hq
    left
    have known := selected.2.2
    have qualified := selected.2.1
    have typed := selected.typed
    have holds := selected.selection
    have exist := selected.existsAt
    have valid_ := selected.valid
    have rt : h.row.R.rootTy h.row.st.frames h.store = d.R.rootTy d.st.frames d.store := h.types
    rw [rt] at known qualified typed
    obtain ⟨targetsTyped, baseTyped⟩ := RowEditAccess.targets_typed (h := g) selected.places qualified
    have roots : ∀ q ∈ w.targets, h.store.root? q.root = d.store.root? q.root :=
      fun q hq => h.typed_same (placed_root (targetsTyped q hq))
    obtain ⟨t, decl⟩ := RowEditClass.qualified_ref qualified
    have user : machineName g.name = false := RowTail.decl_not_machine h.row.toRowRun decl
    have own : Lasting d.f.act (.binding d.f.act g.name) := named_lasting d user
    have stored : d.store.root? (.binding d.f.act g.name) = some w.held :=
      (same.root _ own).symm.trans selected.root
    have resolved := (RowEdit.witness_resolved (d := h.row.toRowRun) (List.prefix_refl pre)
      (by rw [state]; exact mem) selected.member).1
    have start : rootSel d.store d.f.act w.loc.known.root = rootSel h.store d.f.act w.loc.known.root := by
      have agree : RowTail.Agree d.b d.f.act d.store h.store :=
        fun r off => (same.root r fun j eq => off (tempName "arg" j) (.inr ⟨j, rfl⟩) eq).symm
      cases at_ : w.loc.known.root with
      | binding y => rfl
      | constant y => rfl
      | refParam y => exact RowTail.rootSel_agree h.row.toRowRun agree (fun z eq => by cases eq)
      | state y =>
        rcases h.kept.units (.binding d.f.act y) with root | unit
        · simp only [rootSel, root]
        · exfalso
          have none_ : rootSel h.store d.f.act w.loc.known.root = none := by
            rw [at_]
            simp only [rootSel, unit]
          obtain ⟨x, _, places, base⟩ := RowEdit.held_selection selected.places
          have encl := Joins.enclosed_of_selects (Bool.and_eq_true_iff.mp holds).1
          rw [← places, ← base] at encl
          obtain ⟨z, some_⟩ := RowComparison.present encl
          rw [concretize, none_, RowTail.foldl_none] at some_
          cases some_
    have out : ∀ q, q ∈ w.targets ∨ w.held.base.map RunBase.toPlace = some q → q.root.isFrozen = false := by
      intro q hq
      rcases hq with hq | hq
      · obtain ⟨T, root⟩ := (targetsTyped q hq).rooted
        exact Realized.unfrozen_of_type root
      · obtain ⟨b, base, rfl⟩ := Option.map_eq_some_iff.mp hq
        obtain ⟨T, storage⟩ := baseTyped b base
        obtain ⟨T', root⟩ := RowFormedStep.PlaceAt.rooted (.inl (RowEdit.storage_facts storage).1)
        exact Realized.unfrozen_of_type root
    obtain ⟨known', holds'⟩ := RowBinding.known_eq (u := d.store) (s := h.store)
      (fun r ty => (h.typed_same ty).symm) start resolved out known holds
    refine ⟨w, selectedIn_iff.mpr ⟨stored, selected.places, selected.member, holds', ?_, ?_, ?_, ?_⟩, ?_, known', ?_,
      fun q hq asked => h.filled (slots q hq asked)⟩
    · refine List.all_eq_true.mpr fun q hq => ?_
      rw [← same.placeExists q.path (typed_lasting d (placed_root (targetsTyped q hq)))]
      exact List.all_eq_true.mp exist q hq
    · have trace : ∀ (u : Store) (es : List RowEvent), (d.m.afterRow d.strand u es).trace = logged d es :=
        fun u es => RowKept.trace_after d.m (ExitHistory.recording d.reached) d.strand u es
      rw [trace]
      refine (h.kept.says _ own ?_).1
      rw [← trace h.store]
      exact valid_
    · have before : h.store.root? (.binding d.f.act g.name) = some w.held := selected.root
      have places := selected.places
      have part : bindingTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.f.act t g.name =
          bindingTyped d.R.tc h.store (d.R.rootTy d.st.frames d.store) d.f.act t g.name := by
        unfold bindingTyped
        rw [stored, before]
        cases held : w.held with
        | owned v => rfl
        | ref q ks =>
          rw [held] at places
          have places := Option.some.inj places
          exact (CallFill.typed_root (roots q (by rw [← places]; exact List.mem_singleton.mpr rfl))).symm
        | range base es ks =>
          rw [held] at places
          have places := Option.some.inj places
          dsimp only
          cases d.R.tc.elem t with
          | none => rfl
          | some e' =>
            have each : ∀ q ∈ es, typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) e' q =
                typedAt d.R.tc h.store (d.R.rootTy d.st.frames d.store) e' q :=
              fun q hq => (CallFill.typed_root (roots q (by rw [← places]; exact hq))).symm
            exact Bool.eq_iff_iff.mpr
              ⟨fun f => List.all_eq_true.mpr fun q hq => (each q hq).symm.trans (List.all_eq_true.mp f q hq),
                fun f => List.all_eq_true.mpr fun q hq => (each q hq).trans (List.all_eq_true.mp f q hq)⟩
      have word : bindingWord d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.f.act t g.name =
          bindingWord d.R.tc h.store (d.R.rootTy d.st.frames d.store) d.f.act t g.name := by
        refine bindingWord_congr (stored.trans before.symm) fun p ks ref => ⟨rfl, ?_⟩
        rw [Option.some.inj (before.symm.trans ref)] at places
        exact (RowTail.get_congr (p := ⟨p.root, []⟩)
          (roots p (by rw [← Option.some.inj places]; exact List.mem_singleton.mpr rfl))).symm
      unfold holderTyped at typed ⊢
      rw [decl] at typed ⊢
      dsimp only at typed ⊢
      rw [part, word]
      exact typed
    · intro out
      rw [← fit h.begins_nothing out]
      refine (heldFits_same (fun sel some_ q hq => ?_) (h.keys keysLive)).symm
      refine RowTail.get_congr (roots q ?_)
      have places := selected.places
      cases held : w.held with
      | owned v => rw [held] at some_; cases some_
      | ref p ks =>
        rw [held] at some_ places
        rw [← Option.some.inj places]
        obtain rfl := Option.some.inj some_
        exact hq
      | range base es ks =>
        rw [held] at some_ places
        rw [← Option.some.inj places]
        obtain rfl := Option.some.inj some_
        exact hq
    · rw [← qualified]
      refine (RowShares.qualified_congr fun t z some_ => ?_).symm
      suffices same : h.store.root? (RowTail.anchor z).root = d.store.root? (RowTail.anchor z).root from
        ⟨RowTail.typed_congr same, RowTail.placed_congr same⟩
      refine h.typed_same ?_
      obtain ⟨_, z', _, some', placed⟩ := qualified_placed qualified
      obtain rfl := Option.some.inj (some'.symm.trans some_)
      cases z' with
      | one q => exact placed_root (RowEdit.placed_of_selection placed)
      | elems base es =>
        have here : w.held.base = some base := by
          cases held : w.held with
          | owned v => rw [held] at some_; cases some_
          | ref p ks => rw [held] at some_; cases some_
          | range b' es' ks =>
            rw [held] at some_
            cases some_
            rfl
        obtain ⟨T, ty⟩ := baseTyped base (by rw [here]; rfl)
        unfold RowEdit.storageAt at ty
        obtain ⟨t', address, _⟩ := Option.bind_eq_some_iff.mp ty
        exact address_root address
    · rw [← keysLive]
      exact (selectorRootsLive_same (h.keys keysLive)).symm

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

theorem outside_lasting {act : ActId} {q : Place} (out : outsideAct act q = true) : Lasting act q.root := by
  intro j eq
  simp [outsideAct, eq] at out

include h in
/-- A reached entry target has at the cut the type its fit there is of. -/
theorem entry_at {l : Place}
    (mem : l ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ t, holdsFitExcept d.R.tc d.store t l [] = true ∧
      placeTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) t l = true := by
  have lasting := outside_lasting (RowHeldFit.entry_outside h.row (List.mem_append_left _ mem))
  have before := RowFormedStep.before_none h.no_holes h.row.finalBoundary h.begins_nothing h.sound.shaped
  obtain ⟨t, fit, typed⟩ := RowFormedStep.entry_at before mem
  have typed : placeTyped d.R.tc h.store (d.R.rootTy d.st.frames h.store) t l = true := typed
  rw [h.types] at typed
  have root := h.kept.stores.root _ lasting
  refine ⟨t, (holdsFitExcept_congr h.kept.stores lasting).symm.trans fit, ?_⟩
  rcases Bool.or_eq_true_iff.mp typed with part | word
  · exact placeTyped_of_typed ((CallFill.typed_root root).symm.trans part)
  · exact placeTyped_of_word ((wordTyped_congr rfl (RowTail.get_congr (p := ⟨l.root, []⟩) root)).symm.trans word)

include h in
/-- The state of the statement open on entry has at the cut the type its fit
there is of. -/
theorem open_at {l : Place} (mem : l ∈ (d.b.openState d.j d.m.store d.f.act).toList) :
    ∃ t o, l = ⟨.state o, []⟩ ∧ d.R.rootTy d.st.frames d.store l.root = some t ∧
      holdsFitExcept d.R.tc d.store t l [] = true := by
  have lasting := outside_lasting (RowHeldFit.entry_outside h.row (List.mem_append_right _ mem))
  have before := RowFormedStep.before_none h.no_holes h.row.finalBoundary h.begins_nothing h.sound.shaped
  obtain ⟨t, o, eq, root, fit⟩ := RowFormedStep.open_at before mem
  have root : d.R.rootTy d.st.frames h.store l.root = some t := root
  rw [h.types] at root
  exact ⟨t, o, eq, root, (holdsFitExcept_congr h.kept.stores lasting).symm.trans fit⟩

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
    obtain ⟨t, decl⟩ := RowTail.isRef_decl ref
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
    have declared : d.b.decl? x = some (T, .own) := by
      refine RowHeldFit.own_of_typed h.row (s := h.store) (x := x) ?_
      change d.R.rootTy d.st.frames h.store (.binding d.f.act x) = some T
      rw [h.types]
      exact hT
    have mem' : g ∈ (h.row.captures pre).input.holders := by rw [h.state]; exact mem
    obtain ⟨w', selected', _⟩ := h.sound.holds h.row.finalBoundary mem' valid
    have user : machineName g.name = false := by
      obtain ⟨t, decl⟩ := RowEditClass.qualified_ref qualified
      exact RowTail.decl_not_machine h.row.toRowRun decl
    have same : w'.held = w.held := by
      have here := (h.kept.stores.root _ (named_lasting d user)).symm.trans selected'.root
      exact Option.some.inj (here.symm.trans root)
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
  intro C P Ty _ _ d _ _ ordinary pre e post split row s acc path at_
  obtain ⟨standing⟩ := CutRow.standing_at (d := d.cut path) split at_
  exact standing.boundary ordinary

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
