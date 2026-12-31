module

public import Whitefoot.ConcurrencyProof.BorrowEntry
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.HandleCells
public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.ConcurrencyProof.MemberObjectPlaces

/-! # The routes of an entry stay for the whole run [PROG-3, REF-2, SHARE-1]

A reference the entry receives into a frozen object rests on a handle its
caller keeps (`FrozenKept`), directly or through the values of other frozen
objects. That gives a route from a binding of the caller (`EntryPaths`,
`entryPaths_of_kept`), whose handles are in place at the start.

They are in place at every later machine too, as long as the run writes the
caller's bindings only under places that do not cover the first handle
(`EntryChain.anchored`): no step ends a binding of the caller, and a frozen
object's value stays while its object lives, which the handle before it on the
route shows. Neither race freedom nor an order of the events is used.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {c : C} {env : Env} {m n : Machine P}
  {s : EntryStart} {ws : List Place} {ls : List Link} {o : ObjId} {b : Body Ty}

/-- Each frozen object a reference argument reaches has a route from a binding
of the entry's caller, whose handle the writes the entry declares do not
cover. For a parameter the entry's row does not name, nothing is compared. -/
def EntryPaths (b : Body Ty) (start : EntryStart) : Prop :=
  ∀ (x : String) (t : Ty) (h : Held), (x, t, BindMode.ref) ∈ b.params → (x, h) ∈ start.args →
    ∀ p : Place, p ∈ h.targets.getD [] ∨ p ∈ h.support.places → ∀ o, p.root = .frozen o →
      ∃ ls, EntryChain start (if b.row.any (·.path.param == x) then startWrites b start else []) ls o

theorem EntryChain.of_kept (kept : HandleKept s ws o) : ∃ ls, EntryChain s ws ls o := by
  induction kept with
  | caller mem get away => exact ⟨_, .caller mem get away⟩
  | frozen _ get kind has ih =>
    obtain ⟨ls, path⟩ := ih
    obtain ⟨l, there⟩ := HandlePlaces.owned_path _ has
    exact ⟨_, .inner path get kind there has⟩

theorem entryPaths_of_kept (kept : FrozenKept b s) : EntryPaths b s :=
  fun x t h param arg p at_ o root => EntryChain.of_kept (kept x t h param arg p at_ o root)

/-- An entry's route starts in a binding of the caller, so the caller lends
storage. -/
theorem EntryChain.lent (path : EntryChain s ws ls o) : s.caller ≠ [] := by
  induction path with
  | caller mem => exact List.ne_nil_of_mem mem
  | inner _ _ _ _ _ ih => exact ih

/-- An event writes the bindings of the entry's caller only under one of
`ws`. -/
def CallerWritesUnder (ws : List Place) (e : Event) : Prop :=
  ∀ a, e.kind = .access a → a.writes = true → ∀ x, a.place.root = .binding ([], 0) x →
    ∃ w ∈ ws, w.covers a.place = true

private theorem events_of {es : List Event} (h : m.trace.toList ++ es = n.trace.toList) :
    stepEvents m n = es := by
  unfold stepEvents
  rw [← h, show m.trace.size = m.trace.toList.length by simp, List.drop_left]

/-- A handle in a binding of the entry's caller stays at its place while the
run writes only under places that do not cover it. -/
theorem caller_holds {x : String} {path : Path} (lent : FrameReach.Lends c ([], 0))
    (reach : Reaches c env (Machine.start c) m)
    (away : ∀ w ∈ ws, w.covers ⟨.binding ([], 0) x, path⟩ = false)
    (bound : ∀ e ∈ stepEvents (Machine.start c) m, CallerWritesUnder ws e)
    (get : (Machine.start c : Machine P).store.get? ⟨.binding ([], 0) x, path⟩ = HandleCells.handleOf o) :
    m.store.get? ⟨.binding ([], 0) x, path⟩ = HandleCells.handleOf o := by
  refine reaches_invariant (fun u : Machine P =>
    (∀ e ∈ stepEvents (Machine.start c) u, CallerWritesUnder ws e) →
      u.store.get? ⟨.binding ([], 0) x, path⟩ = HandleCells.handleOf o) (fun _ => get) ?_ reach bound
  intro u v src before old step under
  obtain ⟨t, first⟩ := prefix_of_reaches (.refl _) before
  have move := PlaceFrame.step (PlaceFrame.reached before) step
  obtain ⟨es, grown, _⟩ := move.2.2.2
  have all : stepEvents (Machine.start c) v = t ++ es :=
    events_of (by rw [grown, ← first, List.append_assoc])
  rw [all] at under
  have here := old fun e he => under e (List.mem_append_left _ (by rwa [events_of first] at he))
  refine HandleCells.same_handle (congrArg Prod.snd (move.observes ?_ ?_)) here
  · intro e he a kind writes
    rw [events_of grown.symm] at he
    apply Bool.eq_false_iff.mpr
    intro covers
    obtain ⟨w, hw, over⟩ := under e (List.mem_append_right _ he) a kind writes x (ov_covers_iff.mp covers).1.symm
    exact Bool.noConfusion ((away w hw).symm.trans (ov_covers_trans over covers))
  · intro act name root
    obtain ⟨rfl, _⟩ := Root.binding.inj root
    exact iff_of_true (FrameReach.lends_reaches before lent).2.1
      (FrameReach.lends_reaches (before.tail step) lent).2.1

/-- A handle a store holds names a live object. -/
theorem Link.live {l : Link} (stored : StoredHandlesLive m) (at_ : l.atStore m.store) :
    m.liveAt l.obj = true := by
  obtain ⟨w, mem, has⟩ := Store.handleAtRoot at_
    (show l.obj ∈ (Held.owned (.handle l.obj)).handleList from List.mem_cons_self)
  obtain ⟨ob, get, live⟩ := stored _ mem _ has
  simp [Machine.liveAt, get, live]

/-- At every machine of a run that writes the caller's bindings only as the
route allows, each handle of an entry's route is in its place and names a live
object. -/
theorem EntryChain.anchored (path : EntryChain (Code.entryStart (P := P) c) ws ls o)
    (reach : Reaches c env (Machine.start c) m)
    (bound : ∀ e ∈ stepEvents (Machine.start c) m, CallerWritesUnder ws e)
    (stored : StoredHandlesLive m) : Anchored m ls o := by
  refine ⟨path.chain, ?_⟩
  induction path with
  | @caller x v path o mem get away =>
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    have start : (Machine.start c : Machine P).store.get? ⟨.binding ([], 0) x, path⟩ =
        HandleCells.handleOf o := by
      rw [PlaceFrame.get?_root_owned (Machine.start_root?_of_holds (.caller mem)), get]
      rfl
    have there : Link.atStore ⟨⟨.binding ([], 0) x, path⟩, o⟩ m.store :=
      caller_holds ⟨rfl, List.ne_nil_of_mem mem⟩ reach away bound start
    exact ⟨there, Link.live stored there⟩
  | @inner ls i z path o outer get kind at_ _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | tail
    · obtain ⟨l, mem, names⟩ := outer.chain.last
      have alive := (ih l mem).2
      rw [names] at alive
      have root := Machine.start_root?_of_holds (c := c) (record := true) (P := P) (.object get)
      rw [kind] at root
      have same := frozenRootKept C P c env env _ _ m ([], i) (.refl _) (.refl _) reach
        (by rw [Machine.start_obj?_of_get get]; exact Option.some_ne_none _) (by
          unfold Machine.liveAt at alive
          cases ob : m.obj? ([], i) with
          | none => rfl
          | some y =>
            rw [ob] at alive
            exact alive)
      have there : Link.atStore ⟨⟨.frozen ([], i), path⟩, o⟩ m.store := by
        unfold Link.atStore
        rw [PlaceFrame.get?_root_owned (same.trans root), at_]
        rfl
      exact ⟨there, Link.live stored there⟩
    · exact ih l tail

/-- No handle of an entry's route is in the state of a shared object. -/
theorem EntryChain.no_state (path : EntryChain s ws ls o) {l : Link} (mem : l ∈ ls) (u : ObjId) :
    l.place.root ≠ .state u := by
  induction path with
  | caller =>
    obtain rfl := List.mem_singleton.mp mem
    exact fun h => nomatch h
  | inner _ _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact fun h => nomatch h
    · exact ih tail

/-- An entry's route keeps its object for a strand in the context of the
program's root, at every machine of such a run. -/
theorem EntryChain.retaining {actor : StrandId} (path : EntryChain (Code.entryStart (P := P) c) ws ls o)
    (reach : Reaches c env (Machine.start c) m)
    (bound : ∀ e ∈ stepEvents (Machine.start c) m, CallerWritesUnder ws e)
    (stored : StoredHandlesLive m) (same : Ordinary.Same m actor []) : Order.Retaining m actor ls o :=
  ⟨path.anchored reach bound stored, fun _ hl u root => (path.no_state hl u root).elim,
    fun _ hl => path.origin hl same⟩

end Kernel.FrozenBorrow
