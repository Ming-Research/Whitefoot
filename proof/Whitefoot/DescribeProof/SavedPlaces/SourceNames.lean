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

/-! ## What a target records of its source -/

/-- Beside the names of a reference `g` with the target `t`: the values above
one of its places are above all of them, and where the target is a part of
another reference `y`, the locations of `y` name each place `y` holds. It does
not say that a binding holds `y`. -/
def Sourced (S : State σ) (v : SValuation) (a : ArrivalAt σ) (t : RefTarget) (g : Held) : Prop :=
  SourceUnder S v t.root g g ∧ ∀ y below, t.capture = .element y below →
    ∃ h, S.has y = true ∧ contentIn (evalAll σ v S) y = some h ∧ (∃ c, c ∈ heldPlaces g) ∧
      SourceUnder S v t.root h g ∧ NamedReference S v a y t.root h (S.locationsOf t y)

/-- A write asks this of the reference it goes through (`throughPlace`). -/
theorem Sourced.heldWithin (laws : StateLaws σ) (wf : S.WellFormed = true) {t : RefTarget} {g : Held} {ref : String}
    (n : Sourced S v a t g) (has : S.has (S.canon ref) = true)
    (own : NamedReference S v a (S.canon ref) t.root g (S.locationsOf t (S.canon ref)))
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) :
    Kernel.heldWithin σ S v t (t.capture.source (S.canon ref)) = true := by
  have direct : Kernel.heldWithin σ S v t (S.canon ref) = true := by
    have c := canon_of_has wf has
    exact NamedReference.heldWithin (a := a) laws (ref := S.canon ref) (by rw [c]; exact own) (by rw [c]; exact content)
  cases cap : t.capture with
  | element y below =>
    obtain ⟨h, hasY, value, _, _, names⟩ := n.2 y below cap
    have c := canon_of_has wf hasY
    exact NamedReference.heldWithin (a := a) laws (ref := y) (by rw [c]; exact names) (by rw [c]; exact value)
  | _ => exact direct

/-- More conditions on a path leave the locations of the other. -/
theorem locations_more (wf : S.WellFormed = true) {t t' : RefTarget} {y : String} (has : S.has y = true)
    (choice : t'.choice = t.choice) (cond : ∀ l ∈ t.cond, l ∈ t'.cond) :
    S.locationsOf t y ⊆ S.locationsOf t' y := by
  apply Locations.filtered_mono (f := State.onTargetPath t) (g := State.onTargetPath t') wf has
  intro u ok
  simp only [State.onTargetPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok ⊢
  exact ⟨ok.1.trans choice.symm, fun l h => cond l (ok.2 l h)⟩

/-- Another target of the same root and the same source: one below it, one a
join gives a further condition, or one with no source, as a header saves. -/
theorem Sourced.target (wf : S.WellFormed = true) {t t' : RefTarget} {g : Held} (n : Sourced S v a t g)
    (root : t'.root = t.root)
    (cap : ∀ y below, t'.capture = .element y below → (∃ way, t.capture = .element y way) ∧
      t'.choice = t.choice ∧ ∀ l ∈ t.cond, l ∈ t'.cond) : Sourced S v a t' g := by
  refine ⟨by rw [root]; exact n.1, fun y below eq => ?_⟩
  obtain ⟨⟨way, old⟩, choice, cond⟩ := cap y below eq
  obtain ⟨h, has, value, some_, under, ev, ver, names⟩ := n.2 y way old
  rw [root]
  exact ⟨h, has, value, some_, under, ev, ver, names.weaken (locations_more wf has choice cond) (fun _ h => h)⟩

/-- A reference to one place with no source. -/
theorem sourced_place {t : RefTarget} {p : Place} {ks : List Place}
    (cap : ∀ y below, t.capture ≠ .element y below) : Sourced S v a t (.ref p ks) :=
  ⟨under_ref p ks, fun y below eq => absurd eq (cap y below)⟩

/-- A part of what `y` refers to. Its source is `y`, or the source of `y`. -/
theorem Sourced.part (wf : S.WellFormed = true) {y : String} {u t : RefTarget} {h : Held} {p : Place}
    {ks : List Place} {way : SPath} {old : State σ} (has : S.has y = true)
    (content : contentIn (evalAll σ v S) y = some h) (n : Sourced S v a u h)
    (named : NamedReference S v a y u.root h (S.locationsOf u y)) (part : old.partTarget y way u = some t)
    (below : ∃ e ∈ heldPlaces h, e.covers p = true) : Sourced S v a t (.ref p ks) := by
  have under : ∀ {k : Held}, SourceUnder S v u.root k h → SourceUnder S v u.root k (.ref p ks) := fun level =>
    Under.child level fun c hc => by
      obtain rfl := List.mem_singleton.1 (show c ∈ [p] from hc)
      exact below
  have some_ : ∃ c, c ∈ heldPlaces (.ref p ks) := ⟨p, List.mem_cons_self⟩
  unfold State.partTarget at part
  obtain ⟨ver, _, eq⟩ := Option.map_eq_some_iff.1 part
  cases cap : u.capture with
  | plain =>
    simp only [cap] at eq
    subst eq
    exact sourced_place fun _ _ no => by
      change Capture.plain = _ at no
      cases no
  | element y0 below0 =>
    simp only [cap] at eq
    subst eq
    refine ⟨under_ref p ks, fun y1 below1 same => ?_⟩
    obtain ⟨rfl, _⟩ := Capture.element.inj same
    obtain ⟨k, hasK, value, _, level, names⟩ := n.2 y0 below0 cap
    exact ⟨k, hasK, value, some_, under level, names⟩
  | _ =>
    simp only [cap] at eq
    subst eq
    refine ⟨under_ref p ks, fun y1 below1 same => ?_⟩
    obtain ⟨rfl, _⟩ := Capture.element.inj same
    exact ⟨h, has, content, some_, under n.1, named⟩

/-- An extension of the state that leaves the root's place, capture and content. -/
theorem Sourced.carried {t : RefTarget} {g : Held} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (place : w.place t.root = v.place t.root)
    (formal : T.formal? t.root = S.formal? t.root) (store : rootContent T b t.root = rootContent S a t.root)
    (version : ∀ ev, S.rootVer t.root = some ev → ∃ y, T.rootVer t.root = some y ∧
      T.tyOf y = T.tyOf ev ∧ contentIn (evalAll σ w T) y = contentIn (evalAll σ w T) ev)
    (n : Sourced S v a t g) : Sourced T w b t g := by
  refine ⟨n.1.kept wf wt sub keeps place formal, fun y below cap => ?_⟩
  obtain ⟨h, has, value, some_, under, names⟩ := n.2 y below cap
  exact ⟨h, has_of_sub sub has, (content_kept wf wt sub keeps has).trans value, some_,
    under.kept wf wt sub keeps place formal, names.carried wf wt sub keeps has place formal store version⟩

theorem Sourced.quiet {t : RefTarget} {g : Held} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S v w) (place : w.place = v.place)
    (n : Sourced S v a t g) : Sourced T w a t g := by
  refine n.carried wf wt quiet.adds.nodes keeps (congrFun place t.root) (quiet.formal? t.root) ?_
    (fun ev ver => ⟨ev, (quiet.rootVer t.root).trans ver, rfl, rfl⟩)
  unfold rootContent
  rw [quiet.formal?]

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

/-- A return that keeps the heads above each place of `g`, whose names after it
are known. -/
theorem Sourced.returned {t : RefTarget} {x : String} {g : Held} {ls : List HeaderLoc}
    (wf : S.WellFormed = true) (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (keeps : KeepsInputs S v w) (place : w.place = v.place) (formal : T.formal? t.root = S.formal? t.root)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T b w) (caps : Captured S v a) (capsT : Captured T w b)
    (heads : ∀ c ∈ heldPlaces g, ∀ d : Place, d.covers c = true → d ≠ c → SameHead a.store b.store d)
    (own : NamedReference T w b x t.root g ls)
    (writes : ∀ ev, S.rootVer t.root = some ev → ∃ y Q, T.rootVer t.root = some y ∧ T.tyOf y = S.tyOf ev ∧
      CallWrites.Became Q Q (rootContent T b t.root) (contentIn (evalAll σ w T) y) (contentIn (evalAll σ v S) ev))
    (n : Sourced S v a t g) : Sourced T w b t g := by
  refine ⟨n.1.kept wf wt sub keeps (congrFun place _) formal, fun z below cap => ?_⟩
  obtain ⟨h, has, value, ⟨c, hc⟩, under, names⟩ := n.2 z below cap
  exact ⟨h, has_of_sub sub has, (content_kept wf wt sub keeps has).trans value, ⟨c, hc⟩,
    under.kept wf wt sub keeps (congrFun place _) formal,
    NamedReference.returned_above wf wt sub keeps has place formal cover after caps capsT hc (heads c hc) under own
      writes names⟩

end Kernel.DescribeProof.SavedPlaces
