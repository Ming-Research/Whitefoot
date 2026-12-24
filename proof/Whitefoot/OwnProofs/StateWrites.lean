import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowTailSelections
import Whitefoot.OwnProofs.StatesApart

/-!
# Which binding a place in an object's state is reached through

Every location of an access of a node has the root of a place the event
names, of a location the state before it holds, or of a binding. A location
rooted at a state is therefore rooted at the binding of an atomic statement
of the body (`accessed_state`). The row check covers a location written
(`location_source`), so a write lies under a `writes` entry of the row, in a
binding of the activation, or in the state of an object that the binding of a
statement names when the access is made (`write_traced`). An activation
passed a state names that state by no such binding (`StatesApart`), so a
write in it lies under an entry.
-/

namespace Kernel
namespace WriteSource

/-! ## The roots of the locations a node accesses -/

section Roots
variable {Ty : Type} [DecidableEq Ty] {allow : SRoot → Prop} {kw : KeyWidths}

/-- Each location of each access has an allowed root. -/
private def Rooted (allow : SRoot → Prop) (xs : List (SAccess Ty)) : Prop :=
  ∀ sa ∈ xs, ∀ l ∈ sa.locs, allow l.root

omit [DecidableEq Ty] in
private theorem Rooted.nil : Rooted (Ty := Ty) allow [] := fun _ mem => by cases mem

omit [DecidableEq Ty] in
private theorem Rooted.cons {a : SAccess Ty} {xs : List (SAccess Ty)}
    (ha : ∀ l ∈ a.locs, allow l.root) (hs : Rooted allow xs) : Rooted allow (a :: xs) := by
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
    (h : ∀ a ∈ xs, ∀ l ∈ (f a).locs, allow l.root) : Rooted allow (xs.map f) := by
  intro sa mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact h a ha

omit [DecidableEq Ty] in
private theorem rooted_binding (bindings : ∀ y, allow (.binding y)) (y : String) :
    ∀ l ∈ [bindingLoc (Ty := Ty) y], allow l.root := by
  intro l hl
  rw [List.mem_singleton.mp hl]
  exact bindings y

omit [DecidableEq Ty] in
private theorem rooted_extend {ls : List (Loc Ty)} (h : ∀ l ∈ ls, allow l.root) (ss : List (StepR Ty)) :
    ∀ l ∈ ls.map (·.extend ss), allow l.root := by
  intro l hl
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
  have hr := h y hy
  cases y <;> exact hr

omit [DecidableEq Ty] in
private theorem rooted_word {ls : List (Loc Ty)} (h : ∀ l ∈ ls, allow l.root) (p : RPlace Ty) (w : Nat) :
    ∀ l ∈ (wordRead ls p w).locs, allow l.root :=
  rooted_extend h _

omit [DecidableEq Ty] in
private theorem rooted_resolve (bindings : ∀ y, allow (.binding y)) {c : Ctx Ty} {a : AState Ty}
    (good : Joins.Good allow a) {p : RPlace Ty} (hp : allow p.root) : Rooted allow (resolveAccesses kw c a p) := by
  have sym (i : Sym) : Rooted allow (symRead c.body i) := by
    unfold symRead
    split
    · exact .cons (rooted_binding bindings _) .nil
    · exact .nil
  have key (i : Sym) : Rooted allow (keyAccesses kw c.body a i) := by
    unfold keyAccesses
    split
    · rename_i k _
      exact .cons (rooted_binding bindings k)
        (.map fun _ _ _ hl => good.resolve_root (p := keyPlace k) (bindings k) hl)
    · exact .nil
  unfold resolveAccesses
  generalize writtenSteps c p = steps
  obtain ⟨d, written⟩ := steps
  dsimp only
  refine .append ?_ (.flatMap fun n _ => ?_)
  · split
    all_goals first
      | exact .cons (rooted_binding bindings _) .nil
      | exact .nil
  · have pre : ∀ l ∈ resolve a (p.take (d + n)), allow l.root := fun _ hl =>
      good.resolve_root (p := p.take (d + n)) hp hl
    repeat' first
      | exact Rooted.nil
      | exact sym _
      | exact key _
      | exact rooted_word pre _ _
      | refine Rooted.append ?_ ?_
      | refine Rooted.cons ?_ ?_
      | split

omit [DecidableEq Ty] in
private theorem rooted_leaf (bindings : ∀ y, allow (.binding y)) {c : Ctx Ty} {a : AState Ty}
    (good : Joins.Good allow a) {l : Leaf Ty} (place : ∀ p sp, l = .use p sp → allow p.root) :
    Rooted allow (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode <;> simp only [leafAccesses] <;>
      exact .append (rooted_resolve bindings good (place p _ rfl))
        (.cons (fun _ hl => good.resolve_root (place p _ rfl) hl) .nil)

omit [DecidableEq Ty] in
private theorem rooted_leaves (bindings : ∀ y, allow (.binding y)) {c : Ctx Ty} {a : AState Ty}
    (good : Joins.Good allow a) {ls : List (Leaf Ty)}
    (places : ∀ p ∈ ls.filterMap (fun | .use p _ => some p | .lit _ => none), allow p.root) :
    Rooted allow (ls.flatMap (leafAccesses kw c a)) :=
  .flatMap fun _ hl => rooted_leaf bindings good fun p _ eq =>
    places p (List.mem_filterMap.mpr ⟨_, hl, by rw [eq]⟩)

omit [DecidableEq Ty] in
private theorem rooted_args (bindings : ∀ y, allow (.binding y)) {c : Ctx Ty} {a : AState Ty}
    (good : Joins.Good allow a) {args : List (Arg Ty)}
    (owned : ∀ p sp, Arg.own (.use p sp) ∈ args → allow p.root) (refs : ∀ p, Arg.ref p ∈ args → allow p.root) :
    Rooted allow (args.flatMap fun
      | .own l => leafAccesses kw c a l
      | .ref p => resolveAccesses kw c a p) := by
  refine .flatMap fun arg mem => ?_
  cases arg with
  | own l => exact rooted_leaf bindings good fun p sp eq => owned p sp (eq ▸ mem)
  | ref p => exact rooted_resolve bindings good (refs p mem)

/-- Every location of an access of an event has the root of a place the event
names, of a location the state before it holds, or of a binding. -/
private theorem rooted_event (bindings : ∀ y, allow (.binding y)) {c : Ctx Ty} {a : AState Ty}
    (good : Joins.Good allow a) (k : Nat) {e : Ev Ty} (places : ∀ p ∈ e.places, allow p.root) :
    Rooted allow (evAccesses kw c a k e) := by
  have binder := rooted_binding (Ty := Ty) bindings
  have placed {p : RPlace Ty} (hp : p ∈ e.places) {st : AState Ty} (gs : Joins.Good allow st) :
      ∀ l ∈ resolve st p, allow l.root := fun _ hl => gs.resolve_root (places p hp) hl
  have resolved {p : RPlace Ty} (hp : p ∈ e.places) {st : AState Ty} (gs : Joins.Good allow st) :
      Rooted allow (resolveAccesses kw c st p) := rooted_resolve bindings gs (places p hp)
  have covered (l : Leaf Ty) (cov : List Nat) : Rooted allow (if l.consumes then
      cov.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ : SAccess Ty) else []) := by
    split
    · exact .map fun i _ => binder _
    · exact .nil
  cases e with
  | init x s =>
    simp only [evAccesses]
    exact .append (rooted_leaves bindings good places) (.cons (binder x) .nil)
  | assign p s =>
    have later := good.leaves c s.leaves
    have target : p ∈ (Ev.assign p s).places := by simp [Ev.places]
    simp only [evAccesses]
    refine .append (.append (.append
      (rooted_leaves bindings good fun q hq => places q (List.mem_cons_of_mem _ hq)) (resolved target later)) ?_)
      (.cons (placed target later) .nil)
    split
    · exact .cons (placed target later) (.cons (binder _) .nil)
    · exact .nil
  | update p fn args ws =>
    have target : p ∈ (Ev.update p fn args ws).places := by simp [Ev.places]
    simp only [evAccesses]
    refine .append (.append (resolved target good) (.cons (placed target good) .nil)) ?_
    refine rooted_args bindings good (fun q sp mem => places q ?_) (fun q mem => places q ?_)
    all_goals
      simp only [Ev.places]
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
  | swap p q =>
    have left : p ∈ (Ev.swap p q).places := by simp [Ev.places]
    have right : q ∈ (Ev.swap p q).places := by simp [Ev.places]
    simp only [evAccesses]
    exact .append (.append (resolved left good) (resolved right good))
      (.cons (placed left good) (.cons (placed right good) (.cons (placed left good) (.cons (placed right good) .nil))))
  | formRef r p =>
    simp only [evAccesses]
    exact .append (resolved (by simp [Ev.places]) good) (.cons (binder r) .nil)
  | formRange r b lo hi =>
    simp only [evAccesses]
    split
    · exact .append (rooted_resolve bindings good (places b (by simp [Ev.places]))) (.cons (binder r) .nil)
    · exact .nil
  | formEntries r m ks i =>
    simp only [evAccesses]
    exact .append (.append (resolved (by simp [Ev.places]) good) (resolved (by simp [Ev.places]) good))
      (.cons (placed (by simp [Ev.places]) good) (.cons (binder r) .nil))
  | read p | test p v | branch p | handle x p =>
    simp only [evAccesses]
    exact .append (resolved (by simp [Ev.places]) good) (.cons (placed (by simp [Ev.places]) good) .nil)
  | selectRef p v bs =>
    simp only [evAccesses]
    exact .append (resolved (by simp [Ev.places]) good) (.map fun z _ => binder z.1)
  | select l v bs cov =>
    simp only [evAccesses]
    exact .append (.append (rooted_leaf bindings good fun p sp eq => places p (by simp [eq, Ev.places]))
      (.map fun z _ => binder z.1)) (covered l cov)
  | destructure l bs cov =>
    simp only [evAccesses]
    exact .append (.append (rooted_leaf bindings good fun p sp eq => places p (by simp [eq, Ev.places]))
      (.map fun z _ => binder z.1)) (covered l cov)
  | call fn args ws dest tail =>
    simp only [evAccesses]
    refine .append (rooted_args bindings good (fun q sp mem => places q ?_) (fun q mem => places q ?_)) ?_
    · simp only [Ev.places]
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
    · simp only [Ev.places]
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
    · split
      · exact .map fun i _ => binder _
      · exact .nil
  | ret s r =>
    simp only [evAccesses]
    cases s with
    | none => exact .nil
    | some s => exact rooted_leaves bindings good fun p hp => places p (List.mem_append_left _ hp)
  | pop b x =>
    have target : b ∈ (Ev.pop b x).places := by simp [Ev.places]
    have locs := placed target good
    simp only [evAccesses]
    refine .append (resolved target good) (.cons (rooted_word locs _ _) (.cons (rooted_word locs _ _)
      (.cons (rooted_word locs _ _) (.cons ?_ (.cons (rooted_extend locs _) (.cons (binder x) .nil))))))
    cases c.body.placeTy c.tc b with
    | none => intro l hl; cases hl
    | some t => exact rooted_extend locs _
  | share x s t =>
    simp only [evAccesses]
    exact rooted_leaves bindings good places
  | start fn args dest =>
    simp only [evAccesses]
    exact rooted_leaves bindings good places
  | transfer fn n =>
    simp only [evAccesses]
    refine .flatMap fun i _ => .cons (binder _) ?_
    split
    · exact .cons (binder _) (.cons (binder _) .nil)
    · exact .cons (binder _) .nil
    · exact .cons (fun l hl => by cases hl) .nil
  | atomicBegin x p guard =>
    simp only [evAccesses]
    exact .append (resolved (by simp [Ev.places]) good)
      (.cons (placed (by simp [Ev.places]) good) (.cons (binder x) .nil))
  | storeRef | scopeExit | join | joinOne | atomicEnd => exact .nil

end Roots

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A location of an access of the node, rooted at a statement's state, is
rooted at the binding of an atomic statement. -/
theorem accessed_state (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (events : d.node.evs = pre ++ e :: post) {k : Nat} {sa : SAccess Ty}
    (mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input k e)
    {l : Loc Ty} (loc : l ∈ sa.locs) {y : String} (root : l.known.root = .state y) :
    y ∈ d.b.atomicBinders := by
  have here : e ∈ d.node.evs := by rw [events]; simp
  have good := RowBinding.state_good (d := d.toRowRun) (pre := pre) ⟨e :: post, events.symm⟩
  refine rooted_event (allow := RowBinding.StateRoot d.b) (fun z name eq => by cases eq) good k
    (fun p hp name eq => (RowTail.place_not_state d.toRowRun here hp name eq).elim) sa mem l loc y ?_
  rw [← root]
  cases l <;> rfl

/-! ## What a covered location selects -/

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

/-- The place of an access that writes lies under what a `writes` entry of the
row selects, in a binding of the activation, or in the state of the object
the binding of an atomic statement names when the access is made. -/
theorem write_traced (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (writes : x.access.writes = true) :
    (∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        q.covers x.access.place = true) ∨
    (∃ y, x.access.place.root = .binding d.f.act y) ∨
    ∃ y ∈ d.b.atomicBinders, ∃ o ks, x.access.place.root = .state o ∧
      x.before.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) := by
  obtain ⟨⟨pre, e, sa, at'⟩, facts⟩ := x.positions
  obtain ⟨_, matched, _, _⟩ := facts pre e sa at'
  have static := x.static_at at'
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at matched
  obtain ⟨⟨⟨kind, _⟩, _⟩, l, loc, here, _⟩ := matched
  have nonread : sa.kind ≠ .read := by
    intro read
    simp [Access.writes, kind, read] at writes
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have covered := List.all_eq_true.mp
    (nodeAccessesUnderRow (kw := d.widths) (RowEditEvents.node_at d.toRowRun) rowsCovered) sa (List.mem_of_getElem? static)
  have under := List.all_eq_true.mp covered l loc
  rw [show (sa.kind != .read) = true by simpa using nonread] at under
  rcases location_source d.toRowRun under here (fun name eq => by rw [eq]; exact RowTail.rootSel_formationStore _ _ _ _)
      with entry | ⟨y, _, root⟩ | ⟨y, o, root, proot, ks, bound⟩
  · exact .inl entry
  · exact .inr (.inl ⟨y, root⟩)
  · obtain ⟨post, left, right, events, inside, _⟩ := at'
    rw [root] at bound
    exact .inr (.inr ⟨y, accessed_state d events (show sa ∈ _ by rw [inside]; simp) loc root, o, ks, proot, bound⟩)

/-- A write in the state an entry target of the activation names lies under a
`writes` entry of the row: no binding of the function's own statements names
that state [SHARE-2, WAIT-1]. -/
theorem state_write_covered (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (writes : x.access.writes = true)
    {o : ObjId} (root : x.access.place.root = .state o) {name : String} {t : Ty} (param : (name, t, .ref) ∈ d.b.params)
    {v : Held} (saved : d.m.store.root? (.binding d.f.act (entryName name)) = some v) {z : Place}
    (target : z ∈ v.targets.getD [] ∨ v.base = some z) (state : z.root = .state o) :
    ∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        q.covers x.access.place = true := by
  rcases write_traced d x writes with entry | ⟨y, own⟩ | ⟨y, binder, o', ks, there, held⟩
  · exact entry
  · cases own.symm.trans root
  · obtain rfl : o' = o := Root.state.inj (there.symm.trans root)
    exact (StatesApart.at_access d x name t y o' ks v z param binder held saved target state).elim

end WriteSource
end Kernel
