module

public import Whitefoot.DescribeProof.SavedPlaces.Sources
public import Whitefoot.DescribeProof.SavedPlaces.Slots
public import Whitefoot.DescribeProof.HeldReferences.Typed
public import Whitefoot.StateProof.Header.WrittenPlaces
public import Whitefoot.StateProof.Header.HeadsAbove
public import Whitefoot.StateProof.Follows

/-!
# The run a part was taken of, across a write [REF-1, STATE-3]

A write that ends no reference to a part of a run may be at another element of
the run, and take its value away. The values above the part keep their tags and
their numbers of parts, so the run's locations name its elements still.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderArrived StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}

/-- A reference that holds a place shows that its root has a value, in the
version and in the store. -/
theorem NamedReference.whole {x root : String} {g : Held} {locs : List HeaderLoc}
    (n : NamedReference S v a x root g locs) {c : Place} (mem : c ∈ heldPlaces g) {ev : String}
    (ver : S.rootVer root = some ev) :
    (ownedOf (contentIn (evalAll σ v S) ev)).isSome = true ∧ (ownedOf (rootContent S a root)).isSome = true := by
  obtain ⟨ev', ver', names⟩ := n
  obtain rfl := Option.some.inj (ver.symm.trans ver')
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, all⟩ := names c mem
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
          storeView (S.projectionOf r) (w.place r) ((S.projectionOf r).bind (contentIn (evalAll σ w S)))
            a.store]) := by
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

/-- One write that ends no reference to `g`, whose names after it are known. -/
theorem Sourced.wrote {t : RefTarget} {x root old : String} {ty : σ.Ty} {p0 p : Place} {q : Path}
    {y : Option Held} {g : Held} {ls : List HeaderLoc} (wf : S.WellFormed = true)
    (W : Writes.Wrote S T a w root old ty p0 p q y) (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S w a) (capsT : Captured T w b) (put : a.store.put p y = some b.store)
    (spared : Spares p y (some g)) (own : NamedReference T w b x t.root g ls) (n : Sourced S w a t g) :
    Sourced T w b t g := by
  have wt : T.WellFormed = true := W.wf.wellFormed
  have sub : ∀ n ∈ S.nodes, n ∈ T.nodes := W.rooted.adds.nodes
  have keeps : KeepsInputs S w w := fun _ _ => rfl
  have formal := formal?_of_eq W.rooted.known W.rooted.names t.root
  refine ⟨n.1.kept wf wt sub keeps rfl formal, fun z below cap => ?_⟩
  obtain ⟨h, has, value, ⟨c, hc⟩, under, names⟩ := n.2 z below cap
  exact ⟨h, has_of_sub sub has, (content_kept wf wt sub keeps has).trans value, ⟨c, hc⟩,
    under.kept wf wt sub keeps rfl formal,
    NamedReference.wrote_above wf W cover after caps capsT put has hc (spared.held g rfl c hc) under own names⟩

end Kernel.DescribeProof.SavedPlaces
