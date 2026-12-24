import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.ExitGuards
import Whitefoot.OwnProofs.ExitWholeNames
import Whitefoot.OwnProofs.RowHeldFit
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowTailSelections

/-!
# Where a place a row writes comes from

A place a row writes is selected by a location of the node that the row check
covers for a write (`location_source`): it lies under what a `writes` entry
selects from the target its parameter was passed, or it is in a binding of
the activation, or in the state of an object the binding of an atomic
statement names. The last binding named the object when the row started
(`Origin.statement`): a node that begins a statement writes nothing but its
binding.

An end take writes its window's length word, whose location steps through no
slot. The row covers the slot the take consumes, and a row entry's path stops
before a window part (`RowStep`), so the entry that covers the slot is over
the window (`take_origin`).

A write at an address whose type is not primitive, and the window of an end
take, have an origin among the structural entries of the row alone
(`write_structural`, `take_structural`): the row check judges those locations
against these entries (`structuralWritesCovered`). The written place's
declared type is its address type, since each access is checked to be typed
so (`RowEdit.editTyped`).
-/

namespace Kernel

variable {kw : KeyWidths}
namespace WriteSource

open WholeNames

/-! ## The roots of the locations a node writes -/

section Roots
variable {Ty : Type} [DecidableEq Ty] {allow : SRoot → Prop}

/-- Each location of an access that is no read has an allowed root. -/
private def Rooted (allow : SRoot → Prop) (xs : List (SAccess Ty)) : Prop :=
  ∀ sa ∈ xs, sa.kind ≠ .read → ∀ l ∈ sa.locs, allow l.root

omit [DecidableEq Ty] in
private theorem Rooted.nil : Rooted (Ty := Ty) allow [] := fun _ mem => by cases mem

omit [DecidableEq Ty] in
private theorem Rooted.cons {a : SAccess Ty} {xs : List (SAccess Ty)}
    (ha : a.kind ≠ .read → ∀ l ∈ a.locs, allow l.root) (hs : Rooted allow xs) : Rooted allow (a :: xs) := by
  intro sa mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ha
  · exact hs sa mem

omit [DecidableEq Ty] in
private theorem Rooted.append {xs ys : List (SAccess Ty)} (hx : Rooted allow xs) (hy : Rooted allow ys) :
    Rooted allow (xs ++ ys) := by
  intro sa mem
  rcases List.mem_append.mp mem with mem | mem
  · exact hx sa mem
  · exact hy sa mem

omit [DecidableEq Ty] in
private theorem Rooted.flatMap {α : Type} {xs : List α} {f : α → List (SAccess Ty)}
    (h : ∀ a ∈ xs, Rooted allow (f a)) : Rooted allow (xs.flatMap f) := by
  intro sa mem
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp mem
  exact h a ha sa mem

omit [DecidableEq Ty] in
private theorem Rooted.map {α : Type} {xs : List α} {f : α → SAccess Ty}
    (h : ∀ a ∈ xs, (f a).kind ≠ .read → ∀ l ∈ (f a).locs, allow l.root) : Rooted allow (xs.map f) := by
  intro sa mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact h a ha

omit [DecidableEq Ty] in
private theorem Rooted.reads {xs : List (SAccess Ty)} (h : AllReads xs) : Rooted allow xs :=
  fun sa mem nonread => absurd (h sa mem) nonread

omit [DecidableEq Ty] in
private theorem rooted_resolve (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    Rooted allow (resolveAccesses kw c a p) := .reads (allReads_resolve c a p)

omit [DecidableEq Ty] in
private theorem rooted_leaf {c : Ctx Ty} {a : AState Ty} (good : Joins.Good allow a) {l : Leaf Ty}
    (place : ∀ p sp, l = .use p sp → allow p.root) : Rooted allow (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode <;> simp only [leafAccesses] <;>
      exact .append (rooted_resolve c a p)
        (.cons (fun _ _ hl => good.resolve_root (place p _ rfl) hl) .nil)

omit [DecidableEq Ty] in
private theorem rooted_leaves {c : Ctx Ty} {a : AState Ty} (good : Joins.Good allow a) {ls : List (Leaf Ty)}
    (places : ∀ p ∈ ls.filterMap (fun | .use p _ => some p | .lit _ => none), allow p.root) :
    Rooted allow (ls.flatMap (leafAccesses kw c a)) :=
  .flatMap fun _ hl => rooted_leaf good fun p _ eq =>
    places p (List.mem_filterMap.mpr ⟨_, hl, by rw [eq]⟩)

omit [DecidableEq Ty] in
private theorem rooted_args {c : Ctx Ty} {a : AState Ty} (good : Joins.Good allow a) {args : List (Arg Ty)}
    (places : ∀ p sp, Arg.own (.use p sp) ∈ args → allow p.root) :
    Rooted allow (args.flatMap fun
      | .own l => leafAccesses kw c a l
      | .ref p => resolveAccesses kw c a p) := by
  refine .flatMap fun arg mem => ?_
  cases arg with
  | own l => exact rooted_leaf good fun p sp eq => places p sp (eq ▸ mem)
  | ref p => exact rooted_resolve c a p

/-- Every location of an access of an event that is no read has the root of a
place the event names, of a location the state before it holds, or of a
binding. -/
private theorem rooted_event (bindings : ∀ y, allow (.binding y)) {c : Ctx Ty} {a : AState Ty}
    (good : Joins.Good allow a) (k : Nat) {e : Ev Ty} (places : ∀ p ∈ e.places, allow p.root) :
    Rooted allow (evAccesses kw c a k e) := by
  have binder (y : String) : ∀ l ∈ [bindingLoc (Ty := Ty) y], allow l.root := by
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact bindings y
  have placed {p : RPlace Ty} (hp : p ∈ e.places) {st : AState Ty} (gs : Joins.Good allow st) :
      ∀ l ∈ resolve st p, allow l.root := fun _ hl => gs.resolve_root (places p hp) hl
  have extended {ls : List (Loc Ty)} (h : ∀ l ∈ ls, allow l.root) (ss : List (StepR Ty)) :
      ∀ l ∈ ls.map (·.extend ss), allow l.root := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    have hr := h y hy
    cases y <;> exact hr
  have covered (l : Leaf Ty) (cov : List Nat) : Rooted allow (if l.consumes then
      cov.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ : SAccess Ty) else []) := by
    split
    · exact .map fun i _ _ => binder _
    · exact .nil
  cases e with
  | init x s =>
    simp only [evAccesses]
    exact .append (rooted_leaves good places) (.cons (fun _ => binder x) .nil)
  | assign p s =>
    have later := good.leaves c s.leaves
    simp only [evAccesses]
    refine .append (.append (.append (rooted_leaves good fun q hq => places q (List.mem_cons_of_mem _ hq))
      (rooted_resolve _ _ _)) ?_) (.cons (fun _ => placed (by simp [Ev.places]) later) .nil)
    split
    · exact .cons (fun h => absurd rfl h) (.cons (fun _ => binder _) .nil)
    · exact .nil
  | update p fn args ws =>
    simp only [evAccesses]
    refine .append (.append (rooted_resolve _ _ _) (.cons (fun _ => placed (by simp [Ev.places]) good) .nil)) ?_
    exact rooted_args good fun q sp mem => places q (by
      simp only [Ev.places]
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩))
  | swap p q =>
    simp only [evAccesses]
    exact .append (.append (rooted_resolve _ _ _) (rooted_resolve _ _ _))
      (.cons (fun _ => placed (by simp [Ev.places]) good) (.cons (fun _ => placed (by simp [Ev.places]) good)
        (.cons (fun _ => placed (by simp [Ev.places]) good) (.cons (fun _ => placed (by simp [Ev.places]) good)
          .nil))))
  | formRef r p =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _) (.cons (fun _ => binder r) .nil)
  | formRange r b lo hi =>
    simp only [evAccesses]
    split
    · exact .append (rooted_resolve _ _ _) (.cons (fun _ => binder r) .nil)
    · exact .nil
  | formEntries r m ks i =>
    simp only [evAccesses]
    exact .append (.append (rooted_resolve _ _ _) (rooted_resolve _ _ _))
      (.cons (fun h => absurd rfl h) (.cons (fun _ => binder r) .nil))
  | read p | test p v | branch p | handle x p =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _) (.cons (fun h => absurd rfl h) .nil)
  | selectRef p v bs =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _) (.map fun z _ _ => binder z.1)
  | select l v bs cov =>
    simp only [evAccesses]
    exact .append (.append (rooted_leaf good fun p sp eq => places p (by simp [eq, Ev.places]))
      (.map fun z _ _ => binder z.1)) (covered l cov)
  | destructure l bs cov =>
    simp only [evAccesses]
    exact .append (.append (rooted_leaf good fun p sp eq => places p (by simp [eq, Ev.places]))
      (.map fun z _ _ => binder z.1)) (covered l cov)
  | call fn args ws dest tail =>
    simp only [evAccesses]
    refine .append (rooted_args good fun q sp mem => places q ?_) ?_
    · simp only [Ev.places]
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
    · split
      · exact .map fun i _ _ => binder _
      · exact .nil
  | ret s r =>
    simp only [evAccesses]
    cases s with
    | none => exact .nil
    | some s => exact rooted_leaves good fun p hp => places p (List.mem_append_left _ hp)
  | pop b x =>
    have locs := placed (p := b) (by simp [Ev.places]) good
    simp only [evAccesses]
    refine .append (rooted_resolve _ _ _) (.cons (fun h => absurd rfl h) (.cons (fun h => absurd rfl h)
      (.cons (fun h => absurd rfl h) (.cons ?_ (.cons (fun _ => extended locs _) (.cons (fun _ => binder x) .nil))))))
    intro _
    cases c.body.placeTy c.tc b with
    | none => intro l hl; cases hl
    | some t => exact extended locs _
  | share x s t =>
    simp only [evAccesses]
    exact rooted_leaves good places
  | start fn args dest =>
    simp only [evAccesses]
    exact rooted_leaves good places
  | transfer fn n =>
    simp only [evAccesses]
    refine .flatMap fun i _ => .cons (fun _ => binder _) ?_
    split
    · exact .cons (fun _ => binder _) (.cons (fun _ => binder _) .nil)
    · exact .cons (fun _ => binder _) .nil
    · exact .cons (fun _ l hl => by cases hl) .nil
  | atomicBegin x p guard =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _) (.cons (fun h => absurd rfl h) (.cons (fun _ => binder x) .nil))
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => exact .nil

end Roots

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A location of an access of the node that is no read, rooted at a
statement's state, is rooted at the binding of an atomic statement. -/
theorem written_state (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (events : d.node.evs = pre ++ e :: post) {k : Nat} {sa : SAccess Ty}
    (mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input k e) (nonread : sa.kind ≠ .read)
    {l : Loc Ty} (loc : l ∈ sa.locs) {y : String} (root : l.known.root = .state y) :
    y ∈ d.b.atomicBinders := by
  have here : e ∈ d.node.evs := by rw [events]; simp
  have good := RowBinding.state_good (d := d.toRowRun) (pre := pre) ⟨e :: post, events.symm⟩
  refine rooted_event (allow := RowBinding.StateRoot d.b) (fun z name eq => by cases eq) good k
    (fun p hp name eq => (RowTail.place_not_state d.toRowRun here hp name eq).elim) sa mem nonread l loc y ?_
  rw [← root]
  cases l <;> rfl

/-! ## The origin of a written place -/

/-- What gives a place the row writes: a `writes` entry among `row`, a binding
of the activation, or the binding of an atomic statement that names the
object, in the store the row started from. -/
inductive OriginIn (d : RowRun C P Ty) (row : List RowEntry) (p : Place) : Prop
  | entry (e : RowEntry) (mem : e ∈ row) (writes : e.cat = .writes) (q : Place)
      (selected : q ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
      (cover : q.covers p = true) : OriginIn d row p
  | own (y : String) (root : p.root = .binding d.f.act y) : OriginIn d row p
  | statement (y : String) (binder : y ∈ d.b.atomicBinders) (o : ObjId) (root : p.root = .state o)
      (bound : ∃ ks, d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks)) : OriginIn d row p

/-- An origin among all the entries of the activation's row. -/
abbrev Origin (d : RowRun C P Ty) (p : Place) : Prop := OriginIn d d.b.row p

omit [DecidableEq Ty] in
/-- What an entry of the row selects is a place the activation may write. -/
theorem entry_place {s : Store} {b : Body Ty} {act : ActId} {e : RowEntry} (mem : e ∈ b.row)
    (writes : e.cat = .writes) {q : Place}
    (selected : q ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param)))) :
    q ∈ writeEntryPlaces s b act := by
  refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
  simp only [writes, beq_self_eq_true, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self, selected⟩

/-- A location the entries `row` cover for a write selects a place of one of
the three origins, a statement's binding read in the store `st` the location
is in. -/
theorem location_source (d : RowRun C P Ty) {row : List RowEntry} {st : Store} {l : Loc Ty} {p : Place}
    (under : underRow d.context.tc d.context.proves row true l = true)
    (here : concretizesB d.R.tc (d.R.val d.m d.f) st d.f.act l p = true)
    (entry : ∀ name, l.known.root = .refParam name →
      rootSel st d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) :
    (∃ e ∈ row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        q.covers p = true) ∨
    (∃ y, l.known.root = .binding y ∧ p.root = .binding d.f.act y) ∨
    ∃ y o, l.known.root = .state y ∧ p.root = .state o ∧
      ∃ ks, st.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) := by
  have nd : l.known.hasDeref = false := by
    have h := under
    unfold underRow at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  obtain ⟨r, hr, cover⟩ := rootCovers nd here
  have same : p.root = r.root := (ov_covers_iff.mp cover).1
  cases root : l.known.root with
  | refParam y =>
    obtain ⟨e, mem, writes, named, q, hq, qp⟩ := selectedEntry under here (.inr ⟨y, root⟩)
    have start : selPlaces d.R.tc (d.R.val d.m d.f) st d.f.act e.path.place =
        selPlaces d.R.tc (d.R.val d.m d.f) d.m.store d.f.act e.path.place := by
      have same : concretize d.R.tc (d.R.val d.m d.f) st d.f.act e.path.place =
          concretize d.R.tc (d.R.val d.m d.f) d.m.store d.f.act e.path.place := by
        change (e.path.steps.map RowStep.toStepR).foldl (ovStep d.R.tc (d.R.val d.m d.f) st)
            (rootSel st d.f.act (.refParam e.path.param)) =
          (e.path.steps.map RowStep.toStepR).foldl (ovStep d.R.tc (d.R.val d.m d.f) d.m.store)
            (rootSel d.m.store d.f.act (.refParam e.path.param))
        rw [fold_rowSteps, fold_rowSteps, entry _ named]
      rw [ov_selPlaces, ov_selPlaces, same]
    have hq' : q ∈ selPlaces d.R.tc (d.R.val d.m d.f) st d.f.act e.path.place := hq
    rw [start, selPlaces_entry] at hq'
    exact .inl ⟨e, mem, writes, q, hq', qp⟩
  | binding y =>
    rw [root] at hr
    have eq : r = Place.binding d.f.act y := ov_mem_one.mp hr
    exact .inr (.inl ⟨y, rfl, same.trans (congrArg Place.root eq)⟩)
  | constant c =>
    have h := (Bool.and_eq_true_iff.mp (show (!l.known.hasDeref && _) = true from under)).2
    rw [show l.root = .constant c by rw [← root]; cases l <;> rfl] at h
    cases h
  | state y =>
    rw [root] at hr
    simp only [rootSel] at hr
    split at hr
    · rename_i o ks held
      have eq : r = ⟨.state o, []⟩ := ov_mem_one.mp hr
      exact .inr (.inr ⟨y, o, rfl, same.trans (congrArg Place.root eq), ks, held⟩)
    · exact absurd hr ov_mem_none

/-- A reference the binding holds is the one it held when the row started. -/
private def BinderKept (d : RowRun C P Ty) (y : String) (u : Store) : Prop :=
  ∀ held ts, u.root? (.binding d.f.act y) = some held → held.targets = some ts →
    d.m.store.root? (.binding d.f.act y) = some held

/-- The one event of a node that binds the binding of an atomic statement is
the statement's begin. -/
private theorem binder_step (d : RowRun C P Ty) {y : String} (binder : y ∈ d.b.atomicBinders)
    (noBegin : ∀ (p : RPlace Ty) (g : List (RPlace Ty)), Ev.atomicBegin y p g ∉ d.node.evs)
    (x : RowAccess d) (before : BinderKept d y x.before) : BinderKept d y x.after := by
  intro held ts get targets
  obtain ⟨tail, full⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have claims : ∀ a value, RowEvent.access a value ∈ x.added → a.claim = true →
      (value.bind Held.targets).isNone = true := by
    intro a value mem claim
    have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have member : RowEvent.access a value ∈ d.events := by
      rw [full]
      exact List.mem_append_left _ (List.mem_append_right _ mem)
    have check := List.all_eq_true.mp acts.1.1.1 _ member
    simp only [claim, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
    exact check.1
  rcases x.advance.reference_origin claims get targets with old | record
  · exact before held ts old targets
  exfalso
  rcases d.source_records.2 x _ _ _ record with tr | atomic | ⟨pre, e, post, i, z, split, bound, eq, _⟩
  · obtain ⟨i, _, _, eq, _⟩ :=
      RowPrefixReferencesProof.tail_record d (StackOrder.passedOutsideAt d.reached d.f.act) tr
    have user := Guards.binder_not_machine d.reached.1.2.2.2.2.2.2.2.2.1 d.body binder
    rw [(Root.binding.inj eq).2, Creation.argument_machine] at user
    cases user
  · obtain ⟨z, p, guards, last, eq⟩ := atomicBindMatches_root atomic
    obtain rfl := (Root.binding.inj eq).2
    exact noBegin p guards (Ev.mem_of_getLast? last)
  · obtain rfl := (Root.binding.inj eq).2
    have fm := Guards.atomicsFormed_of_form d.reached.1.2.1 d.body
    simp only [Body.atomicsFormed, Bool.and_eq_true] at fm
    have node := List.all_eq_true.mp fm.1.1.2 d.node (List.mem_of_getElem? d.atNode)
    have here := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp node e (by rw [split]; simp))).2
    have no := List.all_eq_true.mp here y (List.mem_of_getElem? bound)
    simp [binder] at no

/-- A reference a statement's binding holds at a boundary of a row that begins
no statement is the one it held when the row started. -/
theorem binder_start (d : RowRun C P Ty) {y : String} (binder : y ∈ d.b.atomicBinders)
    (noBegin : ∀ (p : RPlace Ty) (g : List (RPlace Ty)), Ev.atomicBegin y p g ∉ d.node.evs)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) {q : Place}
    {ks : List Place} (get : s.root? (.binding d.f.act y) = some (.ref q ks)) :
    d.m.store.root? (.binding d.f.act y) = some (.ref q ks) :=
  d.boundary_invariant (Q := BinderKept d y) (fun _ _ old _ => old) (binder_step d binder noBegin) cut _ _ get rfl

/-- The place of an access that is no read has an origin among entries that
cover the location it matched for a write. -/
private theorem access_origin (d : RowContext C P Ty) {row : List RowEntry} (x : RowAccess d.toRowRun)
    (nonread : x.access.kind ≠ .read) {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} (at' : x.atEvent pre e sa)
    (nonread' : sa.kind ≠ .read) {l : Loc Ty} (loc : l ∈ sa.locs)
    (under : underRow d.context.tc d.context.proves row true l = true)
    (here : concretizesB d.R.tc (d.R.val d.m d.f) (formationStore d.m.store x.before d.f.act l.known.root) d.f.act l
      x.access.place = true) :
    OriginIn d.toRowRun row x.access.place := by
  have static := x.static_at at'
  rcases location_source d.toRowRun under here (fun name eq => by rw [eq]; exact RowTail.rootSel_formationStore _ _ _ _)
      with ⟨e, mem, hw, q, hq, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, root, proot, bound⟩
  · exact .entry e mem hw q hq cover
  · exact .own y root
  · obtain ⟨post, left, right, events, inside, _⟩ := at'
    have binder := written_state d events (show sa ∈ _ by rw [inside]; simp) nonread' loc root
    rw [root] at bound
    have noBegin : ∀ (p : RPlace Ty) (g : List (RPlace Ty)), Ev.atomicBegin y p g ∉ d.node.evs := by
      intro p g mem
      have place := (RowShares.begin_write d (d.toRowRun.atomic_only mem) x nonread).1
      rw [place] at proot
      cases proot
    have le : (RowEvent.accesses x.prior).length ≤ (RowEvent.accesses d.events).length := by
      rw [d.toRowRun.access_count]
      exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp static).1
    have kept := d.toRowRun.prefix_invariant (Q := BinderKept d.toRowRun y) (fun _ _ get _ => get)
      (binder_step d.toRowRun binder noBegin) _ le x.path rfl
    obtain ⟨ks, bound⟩ := bound
    exact .statement y binder o proot ⟨ks, kept _ _ bound rfl⟩

/-- Each write of a row has an origin. -/
theorem write_origin (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (writes : x.access.writes = true) :
    Origin d.toRowRun x.access.place := by
  have nonread : x.access.kind ≠ .read := by
    intro read
    simp [Access.writes, read] at writes
  obtain ⟨⟨pre, e, sa, at'⟩, facts⟩ := x.positions
  obtain ⟨_, matched, _, _⟩ := facts pre e sa at'
  have static := x.static_at at'
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at matched
  obtain ⟨⟨⟨kind, _⟩, _⟩, l, loc, here, _⟩ := matched
  have nonread' : sa.kind ≠ .read := kind ▸ nonread
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have covered := List.all_eq_true.mp
    (nodeAccessesUnderRow (kw := d.widths) (RowEditEvents.node_at d.toRowRun) rowsCovered) sa (List.mem_of_getElem? static)
  have under := List.all_eq_true.mp covered l loc
  rw [show (sa.kind != .read) = true by simpa using nonread'] at under
  exact access_origin d x nonread at' nonread' loc under here

/-- The window of an end take of the row has an origin among entries that
cover each location of the window for a write. -/
private theorem window_origin (d : RowContext C P Ty) {row : List RowEntry} {pre post : List (Ev Ty)} {op : RPlace Ty}
    {dest : String} {s : Store} {prior : List RowEvent} (events : d.node.evs = pre ++ .pop op dest :: post)
    (boundary : d.boundary pre s prior) (k : d.toRowRun.TakeAccesses pre op dest s prior)
    (under : ∀ loc ∈ resolve (d.captures pre).input op,
      underRow d.context.tc d.context.proves row true loc = true) :
    OriginIn d.toRowRun row k.window := by
  obtain ⟨G, entry⟩ := d.shares
  have shared := RowShares.shared_of_witnesses
    (RowShares.rowBoundaryWitnesses C P Ty d G entry pre s prior boundary)
  have roots := (d.comparisonAt boundary).2
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 k.len).2 _ _ _ k.lenEvent
  have fresh := (RowPop.window_typed k facts.2.2.2.1).1
  obtain ⟨loc, member, _, holds, _⟩ :=
    RowBinding.take_location events boundary k.type roots shared fresh
  have here : concretizesB d.R.tc (d.R.val d.m d.f) s d.f.act loc k.window = true := by
    apply locHolds_concretizesB holds
    simp [Sel.places]
  have type : d.context.body.placeTy d.context.tc op = some k.windowTy := k.type
  have inside : (⟨.consume, (resolve (d.captures pre).input op).map (·.extend [.part k.windowTy .last]), false,
      some (op.extend [.part k.windowTy .last]), none⟩ : SAccess Ty) ∈
        evAccesses d.widths d.context (d.captures pre).input (d.captures pre).index (.pop op dest) := by
    simp [evAccesses, type]
  rcases location_source d.toRowRun (under loc member) here (fun name _ => roots name) with
    ⟨e, mem, hw, q, hq, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, root, proot, bound⟩
  · exact .entry e mem hw q hq cover
  · exact .own y root
  · have binder := written_state d events inside (fun h => by cases h) (List.mem_map.mpr ⟨loc, member, rfl⟩)
      (show (loc.extend [.part k.windowTy .last]).known.root = .state y by
        rw [← root]; cases loc <;> rfl)
    have noBegin : ∀ (p : RPlace Ty) (g : List (RPlace Ty)), Ev.atomicBegin y p g ∉ d.node.evs := by
      intro p g mem
      have only := d.toRowRun.atomic_only mem
      rw [events] at only
      have here : Ev.pop op dest ∈ [Ev.atomicBegin y p g] := by rw [← only]; simp
      simp at here
    have kept := d.toRowRun.boundary_invariant (Q := BinderKept d.toRowRun y) (fun _ _ get _ => get)
      (binder_step d.toRowRun binder noBegin) boundary
    obtain ⟨ks, bound⟩ := bound
    exact .statement y binder o proot ⟨ks, kept _ _ bound rfl⟩

/-- The window of an end take of the row has an origin. -/
theorem take_origin (d : RowContext C P Ty) {pre post : List (Ev Ty)} {op : RPlace Ty} {dest : String} {s : Store}
    {prior : List RowEvent} (events : d.node.evs = pre ++ .pop op dest :: post) (boundary : d.boundary pre s prior)
    (k : d.toRowRun.TakeAccesses pre op dest s prior) :
    Origin d.toRowRun k.window := by
  refine window_origin d events boundary k fun loc member => ?_
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have type : d.context.body.placeTy d.context.tc op = some k.windowTy := k.type
  have slot : (⟨.consume, (resolve (d.captures pre).input op).map (·.extend [.part k.windowTy .last]), false,
      some (op.extend [.part k.windowTy .last]), none⟩ : SAccess Ty) ∈
        nodeAccesses d.widths d.context d.input d.node.evs := by
    rw [events, (d.toRowRun.capturePositions pre).2.2.2 (.pop op dest :: post), nodeAccessesFrom]
    exact List.mem_append_right _ (List.mem_append_left _ (by simp [evAccesses, type]))
  have covered := List.all_eq_true.mp
    (nodeAccessesUnderRow (kw := d.widths) (RowEditEvents.node_at d.toRowRun) rowsCovered) _ slot
  exact underRow_part (List.all_eq_true.mp covered _ (List.mem_map.mpr ⟨loc, member, rfl⟩))

/-! ### Structural writes -/

omit [Code C P] in
/-- An access with a written place is one its event makes at any index: the
index names whole bindings only. -/
private theorem placed_index {c : Ctx Ty} {st : AState Ty} {k : Nat} {e : Ev Ty} {sa : SAccess Ty}
    (mem : sa ∈ evAccesses kw c st k e) (placed : sa.place ≠ none) : sa ∈ evAccesses kw c st 0 e := by
  have covers {l : Leaf Ty} {cov : List Nat} (h : sa ∈ (if l.consumes then
      cov.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ : SAccess Ty) else [])) : False := by
    split at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact placed rfl
    · cases h
  cases e <;> try exact mem
  case assign q s =>
    cases judged : targetJudgment c (useLeaves c st s.leaves).1 q
    case displaces =>
      simp only [evAccesses, judged, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with ((mem | mem) | mem | mem) | mem
      · exact .inl (.inl (.inl mem))
      · exact .inl (.inl (.inr mem))
      · exact .inl (.inr (.inl mem))
      · exact (placed (by rw [mem])).elim
      · exact .inr mem
    all_goals
      simp only [evAccesses, judged] at mem ⊢
      exact mem
  case select l v bs cov =>
    simp only [evAccesses, List.mem_append] at mem ⊢
    rcases mem with mem | mem
    · exact .inl mem
    · exact (covers mem).elim
  case destructure l bs cov =>
    simp only [evAccesses, List.mem_append] at mem ⊢
    rcases mem with mem | mem
    · exact .inl mem
    · exact (covers mem).elim

/-- What `structuralWritesCovered` checks of an event of the row. -/
private theorem structural_check (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (events : d.node.evs = pre ++ e :: post) :
    (∀ k, ∀ sa ∈ evAccesses d.widths d.context (d.captures pre).input k e, sa.kind ≠ .read → ∀ p, sa.place = some p →
      d.b.structural d.R.tc p = true → ∀ l ∈ sa.locs,
        underRow d.context.tc d.context.proves (d.b.structuralRow d.R.tc).row true l = true) ∧
    ∀ p dest, e = .pop p dest → d.b.structural d.R.tc p = true → ∀ l ∈ resolve (d.captures pre).input p,
      underRow d.context.tc d.context.proves (d.b.structuralRow d.R.tc).row true l = true := by
  obtain ⟨_, _, _, _, _, rows, _⟩ := d.reached.1
  have rows := (Bool.and_eq_true_iff.mp rows).1
  unfold structuralWritesCovered at rows
  have checked := ReleaseOwners.check_at (R := d.R) _ rows d.body d.atNode d.state events
  obtain ⟨front, last⟩ := Bool.and_eq_true_iff.mp checked
  have accesses := (Bool.and_eq_true_iff.mp front).1
  rw [(d.toRowRun.capturePositions pre).2.2.1]
  have covered {p : RPlace Ty} {ls : List (Loc Ty)} (parts : d.b.structural d.R.tc p = true)
      (h : (!d.b.structural d.R.tc p ||
        ls.all (underRow d.context.tc d.context.proves (d.b.structuralRow d.R.tc).row true)) = true) :
      ∀ l ∈ ls, underRow d.context.tc d.context.proves (d.b.structuralRow d.R.tc).row true l = true := by
    rw [parts, Bool.not_true, Bool.false_or] at h
    exact List.all_eq_true.mp h
  constructor
  · intro k sa mem nonread p place parts
    obtain ⟨listed, inList, sameKind, sameLocs, samePlace⟩ :=
      evAccesses_listed _ _ 0 e sa (placed_index mem (by rw [place]; simp))
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp accesses listed inList) with read | under
    · exact (nonread (sameKind.symm.trans (beq_iff_eq.mp read))).elim
    · rw [samePlace, place, sameLocs] at under
      exact covered parts under
  · rintro p dest rfl parts
    exact covered parts last

/-- A write at an address whose type is not primitive has an origin among the
structural entries of the row. -/
theorem write_structural (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (nonread : x.access.kind ≠ .read) {t : Ty}
    (address : RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t)
    (parts : d.R.tc.primitive t = false) :
    OriginIn d.toRowRun (d.b.structuralRow d.R.tc).row x.access.place := by
  obtain ⟨⟨pre, e, sa, at'⟩, facts⟩ := x.positions
  obtain ⟨_, matched, _, operand⟩ := facts pre e sa at'
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at matched
  obtain ⟨⟨⟨kind, _⟩, _⟩, l, loc, here, _⟩ := matched
  have nonread' : sa.kind ≠ .read := kind ▸ nonread
  obtain ⟨post, left, right, events, inside, _⟩ := id at'
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  cases place : sa.place with
  | none =>
    obtain ⟨y, rfl⟩ := RowKept.bound_event _ _ _ e sa mem place nonread' l loc
    have whole : x.access.place = Place.binding d.f.act y := by
      simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places, Loc.known, formationStore] at here
      first | exact here | exact here.symm
    exact .own y (by rw [whole]; rfl)
  | some p =>
    obtain ⟨sel, _, member, fresh, typed⟩ := operand p place
    have noWord : ∀ i, p.steps.getLast? ≠ some (.measure i) := by
      intro i last
      obtain ⟨ys, steps⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨root, path⟩ := p
      dsimp only at steps
      subst steps
      obtain ⟨q, fits, rfl⟩ := RowKept.fresh_measure fresh
      simp only [RowEdit.parentFits, Bool.and_eq_true] at fits
      obtain ⟨u, base⟩ := Option.isSome_iff_exists.mp fits.1
      obtain ⟨at0, _, _, elem⟩ := RowEdit.storage_facts base
      have eq : x.access.place = q.below [i] := by simpa [Sel.places] using member
      rw [eq] at address
      have no := RowHeldFit.layout_untyped (tc := d.R.tc) i at0 elem
      cases address.symm.trans no
    obtain ⟨u, type, address'⟩ := RowEditClass.typed_address typed nonread fun _ => noWord
    have type : d.b.placeTy d.R.tc p = some t := type.trans (address'.symm.trans address)
    have structural : d.b.structural d.R.tc p = true := by simp [Body.structural, type, parts]
    exact access_origin d x nonread at' nonread' loc
      ((structural_check d events).1 _ sa mem nonread' p place structural l loc) here

/-- The window of an end take has a type with parts. -/
private theorem window_parts {d : RowRun C P Ty} {pre : List (Ev Ty)} {op : RPlace Ty} {dest : String} {s : Store}
    {prior : List RowEvent} (k : d.TakeAccesses pre op dest s prior) : d.R.tc.primitive k.windowTy = false := by
  obtain ⟨_, _, _, fresh, _⟩ := k.takeOperand (op.extend [.part k.windowTy .last]) rfl
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ op (.part k.windowTy .last) (by simp)] at fresh
  obtain ⟨z, _, last⟩ := Option.bind_eq_some_iff.mp fresh
  simp only [RowEdit.freshStep] at last
  split at last
  · rename_i fits
    cases z with
    | elems q es => simp [formationStep, selStep] at last
    | one q =>
      have base : RowEdit.storageAt d.R.tc k.take.before (d.R.rootTy d.st.frames k.take.before) q =
          some k.windowTy := beq_iff_eq.mp fits
      exact (Bool.or_eq_false_iff.mp (RowEdit.storage_facts base).2.1).1
  · cases last

/-- The window of an end take of the row has an origin among the structural
entries of the row. -/
theorem take_structural (d : RowContext C P Ty) {pre post : List (Ev Ty)} {op : RPlace Ty} {dest : String} {s : Store}
    {prior : List RowEvent} (events : d.node.evs = pre ++ .pop op dest :: post) (boundary : d.boundary pre s prior)
    (k : d.toRowRun.TakeAccesses pre op dest s prior) :
    OriginIn d.toRowRun (d.b.structuralRow d.R.tc).row k.window :=
  window_origin d events boundary k ((structural_check d events).2 op dest rfl
    (by simp [Body.structural, k.type, window_parts k]))

/-! ## What a row consumes -/

section Consumed
variable {Ty : Type} [DecidableEq Ty]

/-- An unmarked consumption takes an operand of `ls`, or whole bindings. -/
private def Taken (a : AState Ty) (ls : List (Leaf Ty)) (sa : SAccess Ty) : Prop :=
  sa.kind = .consume → sa.updateTarget = false →
    (∃ p, Leaf.use p .move ∈ ls ∧ sa.locs = resolve a p) ∨ ∀ l ∈ sa.locs, ∃ y, l.known.root = .binding y

omit [DecidableEq Ty] in
private theorem taken_other {a : AState Ty} {ls : List (Leaf Ty)} {sa : SAccess Ty} (h : sa.kind ≠ .consume) :
    Taken a ls sa := fun eq => (h eq).elim

omit [DecidableEq Ty] in
private theorem taken_resolve (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) (st : AState Ty) (p : RPlace Ty) :
    RowShares.AllOf (Taken a ls) (resolveAccesses kw c st p) :=
  .reads (fun _ h => taken_other (by rw [h]; decide)) (RowEditEvents.allRead_resolveAccesses c st p)

omit [DecidableEq Ty] in
private theorem taken_leaf (c : Ctx Ty) (a : AState Ty) {ls : List (Leaf Ty)} {l : Leaf Ty} (mem : l ∈ ls) :
    RowShares.AllOf (Taken a ls) (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode with
    | bare =>
      simp only [leafAccesses]
      exact .append (taken_resolve c a ls a p) (.cons (taken_other (by simp)) .nil)
    | move =>
      simp only [leafAccesses]
      exact .append (taken_resolve c a ls a p) (.cons (fun _ _ => .inl ⟨p, mem, rfl⟩) .nil)

omit [DecidableEq Ty] in
private theorem taken_leaves (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) :
    RowShares.AllOf (Taken a ls) (ls.flatMap (leafAccesses kw c a)) :=
  .flatMap fun _ hl => taken_leaf c a hl

omit [DecidableEq Ty] in
private theorem taken_args (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) :
    RowShares.AllOf (Taken a (ownOperands args)) (args.flatMap fun
      | .own l => leafAccesses kw c a l
      | .ref p => resolveAccesses kw c a p) := by
  refine .flatMap fun arg mem => ?_
  cases arg with
  | own l => exact taken_leaf c a (List.mem_filterMap.mpr ⟨.own l, mem, rfl⟩)
  | ref q => exact taken_resolve c a _ a q

private theorem taken_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) (np : ∀ b x, e ≠ .pop b x) :
    RowShares.AllOf (Taken a e.operands) (evAccesses kw c a k e) := by
  have writes {α : Type} (xs : List α) (f : α → SAccess Ty) (h : ∀ x, (f x).kind = .write) (ls : List (Leaf Ty)) :
      RowShares.AllOf (Taken a ls) (xs.map f) := .map fun x _ => taken_other (by rw [h x]; decide)
  cases e with
  | pop b x => exact (np b x rfl).elim
  | init x s =>
    simp only [evAccesses, Ev.operands]
    exact .append (taken_leaves c a _) (.cons (taken_other (by simp)) .nil)
  | assign p s =>
    simp only [evAccesses, Ev.operands]
    refine .append (.append (.append (taken_leaves c a _) (taken_resolve c a _ _ p)) ?_)
      (.cons (taken_other (by simp)) .nil)
    split
    · exact .cons (taken_other (by simp)) (.cons (taken_other (by simp)) .nil)
    · exact .nil
  | update p f args ws =>
    simp only [evAccesses, Ev.operands]
    refine .append (.append (taken_resolve c a _ a p) (.cons ?_ .nil)) (taken_args c a args)
    intro kind mark
    simp only at kind mark
    rw [mark] at kind
    cases kind
  | share x s t =>
    simp only [evAccesses, Ev.operands]
    exact taken_leaves c a _
  | start f args dest =>
    simp only [evAccesses, Ev.operands]
    exact taken_leaves c a _
  | ret s r =>
    cases s with
    | none => exact .nil
    | some s => exact taken_leaves c a s.leaves
  | select l v bs cov =>
    simp only [evAccesses, Ev.operands]
    refine .append (.append (taken_leaf c a (List.mem_singleton_self l)) (writes _ _ (fun _ => rfl) _)) ?_
    split
    · exact writes _ _ (fun _ => rfl) _
    · exact .nil
  | destructure l bs cov =>
    simp only [evAccesses, Ev.operands]
    refine .append (.append (taken_leaf c a (List.mem_singleton_self l)) (writes _ _ (fun _ => rfl) _)) ?_
    split
    · exact writes _ _ (fun _ => rfl) _
    · exact .nil
  | call f args ws dest tail =>
    simp only [evAccesses, Ev.operands]
    refine .append (taken_args c a args) ?_
    split
    · exact writes _ _ (fun _ => rfl) _
    · exact .nil
  | transfer f n =>
    simp only [evAccesses]
    refine .flatMap fun i _ => .cons ?_ ?_
    · exact fun _ _ => .inr fun l hl => ⟨tempName "arg" i, by
        have eq : l = bindingLoc (tempName "arg" i) := List.mem_singleton.mp hl
        subst eq
        rfl⟩
    · split
      · exact .cons (taken_other (by simp)) (.cons (taken_other (by simp)) .nil)
      · exact .cons (taken_other (by simp)) .nil
      · exact .cons (taken_other (by simp)) .nil
  | selectRef p v bs =>
    simp only [evAccesses]
    exact .append (taken_resolve c a _ a p) (writes _ _ (fun _ => rfl) _)
  | swap p q =>
    simp only [evAccesses]
    exact .append (.append (taken_resolve c a _ a p) (taken_resolve c a _ a q))
      (.cons (taken_other (by simp)) (.cons (taken_other (by simp)) (.cons (taken_other (by simp))
        (.cons (taken_other (by simp)) .nil))))
  | formEntries r m ks i =>
    simp only [evAccesses]
    exact .append (.append (taken_resolve c a _ a m) (taken_resolve c a _ a ks))
      (.cons (taken_other (by simp)) (.cons (taken_other (by simp)) .nil))
  | formRange r b lo hi =>
    simp only [evAccesses]
    split
    · exact .append (taken_resolve c a _ a _) (.cons (taken_other (by simp)) .nil)
    · exact .nil
  | atomicBegin x p guard =>
    simp only [evAccesses]
    exact .append (taken_resolve c a _ a p) (.cons (taken_other (by simp)) (.cons (taken_other (by simp)) .nil))
  | read p | test p v | branch p | handle x p | formRef r p =>
    simp only [evAccesses]
    exact .append (taken_resolve c a _ a p) (.cons (taken_other (by simp)) .nil)
  | storeRef | scopeExit | join | joinOne | input | atomicEnd => exact .nil

omit [DecidableEq Ty] in
/-- A place an operand of an event names is a place of the event. -/
private theorem operand_place {e : Ev Ty} {p : RPlace Ty} {mode : Spell} (h : Leaf.use p mode ∈ e.operands) :
    p ∈ e.places := by
  have args {xs : List (Arg Ty)} (h : Leaf.use p mode ∈ ownOperands xs) : Arg.own (.use p mode) ∈ xs := by
    obtain ⟨arg, mem, eq⟩ := List.mem_filterMap.mp h
    cases arg with
    | own l => cases eq; exact mem
    | ref q => cases eq
  cases e with
  | init x s | share x s t =>
    exact List.mem_filterMap.mpr ⟨_, h, rfl⟩
  | assign q s => exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  | update q f xs ws => exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, args h, rfl⟩)
  | call f xs ws dest tail => exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, args h, rfl⟩)
  | start f xs dest => exact List.mem_filterMap.mpr ⟨_, h, rfl⟩
  | ret s r =>
    cases s with
    | none => simp [Ev.operands] at h
    | some s => exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  | select l v bs cov | destructure l bs cov =>
    rw [← List.mem_singleton.mp h]
    exact List.mem_singleton_self p
  | _ => simp [Ev.operands] at h

end Consumed

/-- A row consumes, besides the target of an atomic update, only parts of the
activation's own bindings and the slots its end takes empty: a move takes from
an own-mode binding [OWN-1]. -/
theorem consume_origin (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (kind : x.access.kind = .consume)
    (mark : x.access.updateTarget = false) :
    (∃ y, x.access.place.root = .binding d.f.act y) ∨
    ∃ pre op dest post s prior, d.node.evs = pre ++ .pop op dest :: post ∧ d.boundary pre s prior ∧
      ∃ k : d.toRowRun.TakeAccesses pre op dest s prior, ∃ i,
        x.access.place = k.window.below [Layout.slots, i] := by
  obtain ⟨⟨pre, e, sa, at'⟩, facts⟩ := x.positions
  obtain ⟨_, matched, _, _⟩ := facts pre e sa at'
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at matched
  obtain ⟨⟨⟨kind', mark'⟩, _⟩, l, loc, here, _⟩ := matched
  rw [kind] at kind'
  rw [mark] at mark'
  obtain ⟨post, left, right, events, inside, count⟩ := id at'
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  have binding : ∀ y, l.known.root = .binding y → l.known.hasDeref = false →
      ∃ y, x.access.place.root = .binding d.f.act y := by
    intro y root nd
    obtain ⟨r, hr, cover⟩ := rootCovers nd here
    rw [root] at hr
    have eq : r = Place.binding d.f.act y := ov_mem_one.mp hr
    exact ⟨y, (ov_covers_iff.mp cover).1.trans (congrArg Place.root eq)⟩
  have nd : l.known.hasDeref = false := by
    obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
    have covered := List.all_eq_true.mp
      (nodeAccessesUnderRow (kw := d.widths) (RowEditEvents.node_at d.toRowRun) rowsCovered) sa (List.mem_of_getElem? (x.static_at at'))
    have under := List.all_eq_true.mp covered l loc
    unfold underRow at under
    simpa using (Bool.and_eq_true_iff.mp under).1
  by_cases pop : ∃ b z, e = .pop b z
  · obtain ⟨op, dest, rfl⟩ := pop
    right
    obtain ⟨s, prior, boundary⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
    obtain ⟨k⟩ := d.toRowRun.take_accesses pre op dest post events s prior boundary
    refine ⟨pre, op, dest, post, s, prior, events, boundary, k, ?_⟩
    have type : d.context.body.placeTy d.context.tc op = some k.windowTy := k.type
    have placed : sa.place ≠ none := by
      intro none
      simp only [evAccesses, type, Option.map_some, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with mem | rfl | rfl | rfl | rfl | rfl | rfl
      · have read := RowEditEvents.allRead_resolveAccesses _ _ _ sa mem
        rw [← kind'] at read
        cases read
      all_goals first | (simp [wordRead] at kind'; done) | (simp at none; done)
    rcases k.accesses x sa at' (by rw [← kind']; decide) placed with take | shorten
    · obtain ⟨_, access⟩ := RowPop.matching_access (take.trans k.takeIndex.symm)
      obtain ⟨i, place⟩ := RowPop.take_below k
      exact ⟨i, by rw [access]; exact place⟩
    · obtain ⟨_, access⟩ := RowPop.matching_access (shorten.trans k.shortenIndex.symm)
      have write := k.shortenKind
      rw [← access, kind] at write
      cases write
  · left
    rcases taken_event d.context (d.captures pre).input pre.length e
        (fun b z eq => pop ⟨b, z, eq⟩) sa mem kind'.symm mark'.symm with ⟨p, moved, locs⟩ | own
    · have good := RowEdit.prefix_good (d := d.toRowRun) ⟨e :: post, events.symm⟩
      have ok := Occupancy.moved_operands_ok d.context _ good.liveNodup e (RowBinding.event_clean events) p moved
      rcases RowTail.consume_none ok with ⟨y, own⟩ | ⟨z, state⟩
      · rw [locs, RowEditEvents.resolve_own own, List.mem_singleton] at loc
        subst loc
        exact binding y (RowTail.ownRoot_some own).1 nd
      · have named : p ∈ e.places := operand_place moved
        exact (RowTail.place_not_state d.toRowRun (by rw [events]; simp) named z state).elim
    · obtain ⟨y, root⟩ := own l loc
      exact binding y root nd

end WriteSource
end Kernel
