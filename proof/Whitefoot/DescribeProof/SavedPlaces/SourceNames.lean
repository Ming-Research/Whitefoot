import Whitefoot.DescribeProof.SavedPlaces.Returns
import Whitefoot.DescribeProof.SavedPlaces.Written
import Whitefoot.StateProof.Header.HeadsAbove

/-!
# The names of the run a part was taken of [REF-1, STATE-3]

A part of a run keeps the run's name as its source, also after the binding of
the run was set to another run. Then no history says that the run's other
elements still have values. What keeps the part keeps the values above it, and
these are the values above the run (`SourceUnder`), so the run's locations name
its elements still.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderArrived StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}

/-- `Under` in the view a state has of a root. -/
def SourceUnder (S : State σ) (v : SValuation) (root : String) (h g : Held) : Prop :=
  Under (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) h g

/-- The capture of a formal root is a value of the older state. -/
theorem capture_kept (wf : S.WellFormed = true) (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (keeps : KeepsInputs S v w) (root : String) :
    (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ v S)) := by
  cases hp : S.projectionOf root with
  | none => rfl
  | some c =>
    obtain ⟨d, found, _, rfl⟩ := projection_formal hp
    exact content_kept wf wt sub keeps (has_of_isVal (wf_known wf (root, d) (known_of_formal found)).2)

theorem projection_same {root : String} (formal : T.formal? root = S.formal? root) :
    T.projectionOf root = S.projectionOf root := by
  unfold State.projectionOf
  rw [formal]

theorem SourceUnder.kept {root : String} {h g : Held} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (place : w.place root = v.place root)
    (formal : T.formal? root = S.formal? root) (under : SourceUnder S v root h g) : SourceUnder T w root h g := by
  unfold SourceUnder
  rw [projection_same formal, place, capture_kept wf wt sub keeps root]
  exact under

/-- A reference that holds a place shows that its root has a value, in the
version and in the store. -/
theorem NamedReference.whole {x root : String} {g : Held} {locs : List HeaderLoc}
    (n : NamedReference S v a x root g locs) {c : Place} (mem : c ∈ heldPlaces g) {ev : String}
    (ver : S.rootVer root = some ev) :
    (ownedOf (contentIn (evalAll σ v S) ev)).isSome = true ∧ (ownedOf (rootContent S a root)).isSome = true := by
  obtain ⟨ev', ver', names⟩ := n
  obtain rfl := Option.some.inj (ver.symm.trans ver')
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, all⟩ := names c mem
  obtain ⟨u, one, _⟩ := all _ List.mem_cons_self
  obtain ⟨z, two, _⟩ := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← Writes.contentValue_eq, one, two]
  exact ⟨rfl, rfl⟩

/-- A write that ends no reference to the part `c` keeps the names of the run
`h` it was taken of, also where the write is at another element of the run. -/
theorem NamedReference.wrote_above {t : RefTarget} {x z r root old : String} {ty : σ.Ty} {p0 p c : Place}
    {q : Path} {y : Option Held} {h g : Held} {ls : List HeaderLoc} (wf : S.WellFormed = true)
    (W : Writes.Wrote S T a w root old ty p0 p q y) (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S w a) (capsT : Captured T w b) (put : a.store.put p y = some b.store) (hx : S.has x = true)
    (mem : c ∈ heldPlaces g) (spared : p.covers c = true → p = c) (under : SourceUnder S w r h g)
    (part : NamedReference T w b z r g ls)
    (n : NamedReference S w a x r h (S.locationsOf t x)) : NamedReference T w b x r h (T.locationsOf t x) := by
  obtain ⟨ev, ver, names⟩ := n
  have wt : T.WellFormed = true := W.wf.wellFormed
  have sub : ∀ n ∈ S.nodes, n ∈ T.nodes := W.rooted.adds.nodes
  have keeps : KeepsInputs S w w := fun _ _ => rfl
  have proj : T.projectionOf r = S.projectionOf r := projection_same (formal?_of_eq W.rooted.known W.rooted.names r)
  have parent := capture_kept wf wt sub keeps r
  obtain ⟨e, now⟩ := Option.isSome_iff_exists.1 (W.keeps r (by rw [ver]; rfl))
  obtain ⟨value, stored⟩ := part.whole mem now
  have post := root_storeView after capsT now
  rw [proj, parent] at post
  rw [post] at stored
  rw [Writes.contentValue_eq, root_storeView cover caps ver] at names
  have heads := under.heads (s := a.store) (t := b.store) mem fun d over ne =>
    put_head put fun high => ne (by
      have same := spared (ov_covers_trans high over)
      subst same
      exact Kernel.covers_antisymm over high)
  have kept := names.kept_above (List.mem_cons_of_mem _ List.mem_cons_self) stored heads
  have hev : S.has ev = true := has_of_isVer (wf_rootVer wf (r, ev) (mem_of_lookup _ ver))
  have both : T.tyOf e = S.tyOf ev ∧ NamesHeld σ (S.locationsOf t x) r (S.projectionOf r) (w.place r)
      ((S.projectionOf r).bind (contentIn (evalAll σ w S))) (S.tyOf ev) (S.tyOf x) h
      (ownedOf (contentIn (evalAll σ w T) e) ::
        storeView (S.projectionOf r) (w.place r) ((S.projectionOf r).bind (contentIn (evalAll σ w S))) b.store ::
        [ownedOf (contentIn (evalAll σ w S) ev),
          storeView (S.projectionOf r) (w.place r) ((S.projectionOf r).bind (contentIn (evalAll σ w S))) a.store]) := by
    by_cases eq : r = root
    · subst eq
      obtain rfl : old = ev := Option.some.inj (W.rootVer.symm.trans ver)
      obtain ⟨type, wrote⟩ := W.mine (r, e) (mem_of_lookup _ now) rfl
      have lands := landsFrom_of W.lands
      rw [← W.place, ← cover.2.1] at lands
      exact ⟨type.trans W.oldTy.symm, kept.put_above (List.mem_cons_of_mem _ List.mem_cons_self) wrote value
        (under.off mem lands spared)⟩
    · obtain ⟨o, was, content, type⟩ := W.current r e eq now
      obtain rfl : ev = o := Option.some.inj (ver.symm.trans was)
      refine ⟨type.trans (tyOf_cases wf wt sub (.inl hev)), kept.weaken (fun _ h => h) ?_⟩
      rw [content, content_kept wf wt sub keeps hev]
      intro c hc
      rcases List.mem_cons.1 hc with eq | mem
      · rw [eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact mem
  refine ⟨e, now, ?_⟩
  rw [Locations.locations_in t wf wt sub hx, proj, parent, both.1, tyOf_cases wf wt sub (.inl hx),
    Writes.contentValue_eq, post]
  refine both.2.weaken (fun _ h => h) fun c hc => ?_
  rcases List.mem_cons.1 hc with eq | mem
  · rw [eq]
    exact List.mem_cons_self
  · rw [List.mem_singleton.1 mem]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- A return that keeps the tag and the number of parts of each value above the
part `c` keeps the names of the run `h` it was taken of. -/
theorem NamedReference.returned_above {t : RefTarget} {x z root : String} {c : Place} {h g : Held}
    {ls : List HeaderLoc} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (hx : S.has x = true) (place : w.place = v.place) (formal : T.formal? root = S.formal? root)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T b w) (caps : Captured S v a) (capsT : Captured T w b)
    (mem : c ∈ heldPlaces g)
    (heads : ∀ d : Place, d.covers c = true → d ≠ c → SameHead a.store b.store d)
    (under : SourceUnder S v root h g) (part : NamedReference T w b z root g ls)
    (writes : ∀ ev, S.rootVer root = some ev → ∃ y Q, T.rootVer root = some y ∧ T.tyOf y = S.tyOf ev ∧
      CallWrites.Became Q Q (rootContent T b root) (contentIn (evalAll σ w T) y) (contentIn (evalAll σ v S) ev))
    (n : NamedReference S v a x root h (S.locationsOf t x)) :
    NamedReference T w b x root h (T.locationsOf t x) := by
  obtain ⟨ev, ver, names⟩ := n
  obtain ⟨y, Q, now, type, wrote⟩ := writes ev ver
  have stored := (part.whole mem now).2
  have post := root_storeView after capsT now
  rw [projection_same formal, place, capture_kept wf wt sub keeps root] at post
  rw [post] at stored
  rw [Writes.contentValue_eq, root_storeView cover caps ver] at names
  have kept := names.kept_above (List.mem_cons_of_mem _ List.mem_cons_self) stored (under.heads mem heads)
  have written := kept.written (List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [post]; exact List.mem_cons_self) wrote
  refine ⟨y, now, ?_⟩
  rw [Locations.locations_in t wf wt sub hx, projection_same formal, place, capture_kept wf wt sub keeps root, type,
    tyOf_cases wf wt sub (.inl hx), Writes.contentValue_eq, post]
  refine written.weaken (fun _ h => h) fun c hc => ?_
  rcases List.mem_cons.1 hc with eq | mem
  · rw [eq]
    exact List.mem_cons_self
  · rw [List.mem_singleton.1 mem]
    exact List.mem_cons_of_mem _ List.mem_cons_self

end Kernel.DescribeProof.SavedPlaces
