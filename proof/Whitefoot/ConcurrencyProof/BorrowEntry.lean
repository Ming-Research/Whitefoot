import Whitefoot.ConcurrencyProof.BorrowHome
import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.ConcurrencyProof.StorePut

/-! # Entry holder paths and outward writes

Use the physical binding in the chosen entry chain. A write bound
which does not cover a handle is disjoint from it when that bound
exists in the same store. A handle has no writable children.
-/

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
