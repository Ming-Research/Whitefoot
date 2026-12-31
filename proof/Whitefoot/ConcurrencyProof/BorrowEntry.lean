module

public import Whitefoot.ConcurrencyProof.BorrowHome
public import Whitefoot.ConcurrencyProof.BorrowReplay
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.ConcurrencyProof.StorePut

/-! # Entry holder paths and outward writes

Use the physical binding in the chosen entry chain. A write bound
which does not cover a handle is disjoint from it when that bound
exists in the same store. A handle has no writable children.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

variable {P : Type} {entry : EntryStart} {ws : List Place} {ls : List Link}
  {o : ObjId} {l : Link} {m : Machine P} {actor : StrandId}

/-- Keep the write exclusion of the exact outside occurrence, also
when the selected handle itself is inside a frozen object. -/
theorem EntryChain.binding (path : EntryChain entry ws ls o) (mem : l ∈ ls)
    {act : ActId} {name : String} (root : l.place.root = .binding act name) :
    act = ([], 0) ∧ ∀ w ∈ ws, w.covers l.place = false := by
  induction path with
  | caller _ _ away =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨(Root.binding.inj root).1.symm, away⟩
  | inner _ _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases root
    · exact ih tail

/-- An actual write on a caller root must be bounded by an entry
write. On a frozen root the same comparison must rule out a write
altogether, including a cleanup. -/
theorem EntryChain.intact {events : List Event} (path : EntryChain entry ws ls o)
    (bound : ∀ l ∈ ls, ∀ e ∈ events, ∀ a, e.kind = .access a → a.writes = true →
      l.place.root = a.place.root →
      ∃ name, l.place.root = .binding ([], 0) name ∧ ∃ w ∈ ws, w.covers a.place = true)
    (scope : ∀ l ∈ ls, ∀ e ∈ events, ∀ rs, e.kind = .scopeEnd rs →
      rs.contains l.place.root = false) : Intact ls events := by
  refine Intact.ofWrites ?_ scope
  intro l hl e he a kind writes
  apply Bool.eq_false_iff.mpr
  intro covers
  obtain ⟨_, root, w, hw, over⟩ := bound l hl e he a kind writes (ov_covers_iff.mp covers).1
  exact Bool.noConfusion (((path.binding hl root).2 w hw).symm.trans (ov_covers_trans over covers))

theorem EntryChain.scope {opening : Option Opening} {since : Nat} {h : History}
    (path : EntryChain entry ws ls o) : inScope ls opening since h = true := by
  induction path with
  | caller => rfl
  | inner _ _ _ _ _ ih => exact ih

/-- Evidence for one particular entry occurrence through a row
prefix. The write comparison is required even for support places
which were outside the call comparison. -/
structure EntrySegment (m : Machine P) (s : Store) (h : History)
    (ws : List Place) (ls : List Link) : Prop where
  bound : ∀ l ∈ ls, ∀ e ∈ h.toList, ∀ a, e.kind = .access a → a.writes = true →
    l.place.root = a.place.root →
    ∃ name, l.place.root = .binding ([], 0) name ∧ ∃ w ∈ ws, w.covers a.place = true
  scope : ∀ l ∈ ls, ∀ e ∈ h.toList, ∀ rs, e.kind = .scopeEnd rs →
    rs.contains l.place.root = false
  current : ∀ l ∈ ls, l.atStore m.store ∧ l.atStore s ∧ Kind m l.obj .frozen

/-- Compose the selected entry path and every other occurrence with
the binding actually read. Each dependency needs its own formation
lookup, independently of its current value. -/
theorem Entry.source {Ty : Type} [DecidableEq Ty] {body : Body Ty} {name : String}
    {ctx : Context P} {es : List RowEvent} {s : Store} {p : Place} {r : Read}
    {b : Loan} {idx : Nat} (formed : Entry body entry name b o)
    (read : Occurs ctx r) (earlier : r.before es) (binding : Binding ctx r b idx es)
    (covers : b.selected.covers p = true)
    (selected : EntrySegment ctx.machine s (history ctx es)
      (if body.row.any (·.path.param == name) then startWrites body entry else []) b.links)
    (others : ∀ d ∈ b.others, (∀ l ∈ d.links, l.atStore b.formed) ∧
      EntrySegment ctx.machine s (history ctx es)
        (if body.row.any (·.path.param == name) then startWrites body entry else []) d.links) :
    Source ctx es s p (.borrowed r b idx) o := by
  refine .borrowed read earlier formed.formation binding (fun l hl => (selected.current l hl).1)
    ⟨?_, ?_, fun l hl => (selected.current l hl).2.1⟩
    (fun l hl => (selected.current l hl).2.2) ⟨formed.complete, formed.path.scope, ?_⟩ covers
  · rw [formed.initial]
    exact Nat.zero_le _
  · rw [formed.initial, List.drop_zero]
    exact formed.path.intact selected.bound selected.scope
  · intro d hd
    obtain ⟨i, root, since, store, path⟩ := formed.otherPaths d hd
    obtain ⟨lookup, part⟩ := others d hd
    refine ⟨⟨i, root, path.chain⟩, by rw [since]; exact Nat.zero_le _, path.scope, ?_, ?_⟩
    · rw [since, List.drop_zero]
      exact path.intact part.bound part.scope
    · intro l hl
      rw [store]
      exact ⟨lookup l hl, part.current l hl⟩

theorem EntryChain.origin (path : EntryChain entry ws ls o) (mem : l ∈ ls)
    (same : Ordinary.Same m actor []) : BindingOrigin m actor l.place := by
  constructor
  · intro act name root
    rw [(path.binding mem root).1]
    exact same
  · intro act name root
    rw [(path.binding mem root).1]
    exact ⟨0, ⟨m.originOf actor ++ [0], rfl⟩⟩

theorem Link.apart {s : Store} {w : Place} (get : l.atStore s)
    (exists_ : s.placeExists w = true) (away : w.covers l.place = false) :
    w.overlaps l.place = false := by
  unfold Place.overlaps
  rw [away, Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro cover
  obtain ⟨root, tail, eq⟩ := ov_covers_iff.mp cover
  rcases List.eq_nil_or_concat tail with rfl | ⟨front, i, rfl⟩
  · have reverse : w.covers l.place = true := by
      rw [List.append_nil] at eq
      exact ov_covers_iff.mpr ⟨root.symm, by rw [eq]; exact List.prefix_refl _⟩
    exact Bool.noConfusion (away.symm.trans reverse)
  · have part := (PlaceFrame.exists_iff s w).mp exists_
    have child := part.2.2 (l.place.path ++ front) i
      (by rw [← eq, List.concat_eq_append, List.append_assoc])
    unfold PlaceFrame.hasPart at child
    unfold Link.atStore at get
    rw [root, StorePut.get?_append s l.place front, get] at child
    cases front <;> cases child

/-- The substituted bound has to enclose the opposing branch. Only
writes that can reach the entry binding are needed. -/
theorem EntryChain.callerLayer {bounds : MemberSite P → Frame P → List Place → Prop}
    {b : MemberSite P} {z : StrandId} {key : MemberKey} {s : Store}
    (path : EntryChain entry ws ls o) (mem : l ∈ ls)
    {act : ActId} {name : String} (root : l.place.root = .binding act name)
    (get : l.atStore s) (valid : ∀ w ∈ ws, s.placeExists w = true)
    (start : b.Starts z key) {f : Frame P} (frame : f ∈ b.starter.frames)
    (bound : bounds b f ws)
    (contains : ∀ (i : Nat) (e : Event) (d : Access), m.trace[i]? = some e →
      e.kind = .access d → d.writes = true → m.objectReleaseAt i = false →
      z <+: e.origin → d.place.root = l.place.root → ∃ q ∈ ws, q.covers d.place = true) :
    Ordinary.CallerLayer bounds m b z l.place := by
  obtain ⟨owner, away⟩ := path.binding mem root
  refine ⟨?_, f, frame, ws, bound, fun w hw => Link.apart get (valid w hw) (away w hw), contains⟩
  rw [root, owner]
  intro own
  change z.isPrefixOf [] = true at own
  obtain ⟨rest, eq⟩ := List.isPrefixOf_iff_prefix.mp own
  have empty := (List.append_eq_nil_iff.mp eq).1
  rw [start.2.2.2.2.1] at empty
  exact List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp empty).2

/-- At entry every link already has an object record. Compare its
unique creation with the actual later event, even for a dependency
or a container which has no read event of its own. -/
theorem Anchored.createdBefore {C : Type} [Code C P] {c : C} {env : Env}
    {i j : Nat} {d e : Event}
    (held : Anchored (Machine.start c : Machine P) ls o) (mem : l ∈ ls)
    (reach : Reaches c env (Machine.start c) m)
    (seen : m.trace[i]? = some d) (made : d.kind = .create l.obj)
    (later : (Machine.start c : Machine P).trace.size ≤ j)
    (event : m.trace[j]? = some e) : HappensBefore m.trace i j := by
  obtain ⟨ob, get, _⟩ := HandleOrder.there_of_live (held.links l mem).2
  have start : Reaches c env (Machine.start c : Machine P) (Machine.start c) := .refl _
  obtain ⟨k, first, atStart, kind⟩ := HandlePlaces.creation_of start
    (show (Machine.start c : Machine P).obj? l.obj ≠ none by rw [get]; simp)
  have atCut := HandleOrder.at_longer (prefix_of_reaches start reach) atStart
  obtain rfl := HandleOrder.create_once reach seen atCut made kind
  exact HandlePlaces.start_first reach (StrandTrace.inside atStart) atCut _
    j e (Nat.le_refl _) later event

end Kernel.FrozenBorrow
