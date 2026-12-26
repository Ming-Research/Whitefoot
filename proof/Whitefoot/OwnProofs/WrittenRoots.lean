import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.ExitWholeNames
import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowTailSelections

/-!
# What the location of a write is rooted at

A location of a node that a write is made at has the root of a place its
event names, of a location the state before the event holds, or of a binding.
So one rooted at a statement's state is rooted at the binding of an atomic
statement (`written_state`). What a location that the row covers for a write
selects lies under what a `writes` entry selects, in a binding of the
activation, or in the state a statement binding names then
(`location_source`).
-/

namespace Kernel

variable {kw : ReadWidths}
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
    cases mode with
    | bare =>
      simp only [leafAccesses]
      exact .append (rooted_resolve c a p) (.reads fun _ h => valueRead_read h)
    | move =>
      simp only [leafAccesses]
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
  | read p =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _) (.reads fun _ h => valueRead_read h)
  | test p v | branch p | handle x p =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _) (.cons (fun h => absurd rfl h) .nil)
  | decide p claim =>
    simp only [evAccesses]
    exact .append (rooted_resolve _ _ _)
      (.cons (fun h => absurd rfl h) (.cons (fun _ _ hl => by cases hl) .nil))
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
  | close x y =>
    simp only [evAccesses]
    exact .cons (fun _ => binder x) .nil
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

/-- A location the entries `row` cover for a write selects a place of one of
the three origins, a statement's binding read in the store `st` the location
is in. -/
theorem location_source (d : RowRun C P Ty) {row : List RowEntry} {st : Store} {l : Loc Ty} {p : Place}
    (under : underRow d.context.tc d.context.proves row true l = true)
    (stored : l.stored d.R.tc (d.R.val d.m d.f) st d.f.act p = true)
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
  obtain ⟨r, hr, cover⟩ := storedRoot nd stored
  have same : p.root = r.root := (ov_covers_iff.mp cover).1
  cases root : l.known.root with
  | refParam y =>
    obtain ⟨e, mem, writes, named, q, hq, qp⟩ := selectedEntry under stored (.inr ⟨y, root⟩)
    have held : ∀ u : Store, rootSel u d.f.act (.refParam e.path.param) =
        (u.root? (.binding d.f.act (entryName e.path.param))).bind Held.sel? := by
      intro u
      simp only [rootSel]
      cases u.root? (.binding d.f.act (entryName e.path.param)) with
      | none => rfl
      | some h => cases h <;> rfl
    refine .inl ⟨e, mem, writes, q, ?_, qp⟩
    unfold heldRowPlaces at hq ⊢
    rwa [← held st, entry _ named, held] at hq
  | binding y =>
    rw [root] at hr
    have eq : r = Place.binding d.f.act y := ov_reach_one.mp hr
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
      have eq : r = ⟨.state o, []⟩ := ov_reach_one.mp hr
      exact .inr (.inr ⟨y, o, rfl, same.trans (congrArg Place.root eq), ks, held⟩)
    · exact absurd hr ov_reach_none

end WriteSource
end Kernel
