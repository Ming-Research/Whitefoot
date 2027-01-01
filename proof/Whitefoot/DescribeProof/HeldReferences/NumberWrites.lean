module

public import Whitefoot.DescribeProof.HeldReferences.NumberTracking
public import Whitefoot.StateProof.Edges

/-! # A surviving length across a write

The binding's validity protects the path to the map and the keys.
The write must also miss the table itself. Entry writes can change
the map without touching its table.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof Kernel.WaysKept

variable {σ : StateSetting} {s t : Store} {p q : Place} {ks : List Place}
  {y : Option Held} {kind : WriteKind} {st : State σ} {v : SValuation} {x : String} {ty : σ.Ty}

theorem heads_of_event {h : Held} (put : s.put p y = some t)
    (gone : y = none → kind = .consumed) (kept : h.endedBy (kind.event p) = false) :
    HeadsKept s t h := by
  have spares := spares_of_event gone kept
  intro z d above reason
  apply RowKept.Edit.head (.inr ⟨y, put⟩)
  intro over
  have covers := covers_through over above
  rcases reason with ⟨mem, ne⟩ | mem
  · have eq := spares.held h rfl z mem covers
    exact ne (covers_antisymm above (eq ▸ over))
  · have support := (Bool.or_eq_false_iff.mp kept).2
    have off : p.covers z = false := by
      cases kind <;> exact any_none (f := rangePathEnds _) support mem
    cases off.symm.trans covers

theorem table_of_put {w : EntriesWord} (put : s.put p y = some t)
    (off : p.overlaps (w.map.below [Layout.lengths]) = false) :
    TablesKept s t w.held := by
  intro u same a here inside
  obtain rfl := MapPaths.held_inj same
  rw [ownedAt_put put off]
  unfold Place.below
  rw [ownedAt_suffix, here, Option.bind_some]
  exact MapPaths.inMap_iff.mp inside

/-- For a nonempty path the same placement of the root as in settled_put
suffices. There is no placement obligation for the scalar itself. -/
theorem length_put {w : EntriesWord} {tg : RefTarget} (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (hit : targetAt σ st v s tg (.ref w.place w.keys) ty = true)
    (laws : StateLaws σ) {A : Place → σ.Ty → Prop} (al : Aligned σ s A)
    {tp : σ.Ty} (led : Reached σ s A p tp) (edit : s.put p y = some t)
    (gone : y = none → kind = .consumed) (kept : w.held.endedBy (kind.event p) = false)
    (off : p.overlaps (w.map.below [Layout.lengths]) = false)
    (base : tg.path ≠ [] → ∀ r ver u g, v.place tg.root = some r → st.rootVer tg.root = some ver →
      st.tyOf ver = some u → parentIn (evalAll σ v st) (st.projectionOf tg.root) r = some g →
      ∀ z ∈ g.typedPlaces u, z.1.covers w.place = true → Placed σ s A z) :
    targetAt σ st v t tg (.ref w.place w.keys) ty = true ∧ ReferentThere σ t ty (.ref w.place w.keys) := by
  have spares := spares_of_event gone kept
  exact length_kept laws (q := w.place) (ks := w.keys) (tg := tg)
    (heads_of_event edit gone kept) (table_of_put edit off) (by
      intro r ver u g hp hr _ ht hb m walk over
      refine source_kept laws al led edit walk (fun ne z hz above =>
        base ne r ver u g hp hr ht hb z hz (covers_through above over))
        (spared_above (spares.held _ rfl w.place List.mem_cons_self) over) ?_
      intro empty
      apply Bool.eq_false_iff.mpr
      intro covers
      have no := spares.out empty _ rfl w.place (.inr List.mem_cons_self)
      cases no.symm.trans (covers_through covers over)) length other hit

theorem SelectsLength.put {w : EntriesWord} (sel : SelectsLength st v s x w.place w.keys ty)
    (laws : StateLaws σ) {A : Place → σ.Ty → Prop} (al : Aligned σ s A)
    {tp : σ.Ty} (led : Reached σ s A p tp) (edit : s.put p y = some t)
    (gone : y = none → kind = .consumed) (kept : w.held.endedBy (kind.event p) = false)
    (off : p.overlaps (w.map.below [Layout.lengths]) = false)
    (base : ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      tg.path ≠ [] → ∀ r ver u g, v.place tg.root = some r → st.rootVer tg.root = some ver →
      st.tyOf ver = some u → parentIn (evalAll σ v st) (st.projectionOf tg.root) r = some g →
      ∀ z ∈ g.typedPlaces u, z.1.covers w.place = true → Placed σ s A z) :
    SelectsLength st v t x w.place w.keys ty ∧ ReferentThere σ t ty w.held := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  have now := length_put length other hit laws al led edit gone kept off (base tg one)
  exact ⟨⟨tg, one, length, other, now.1⟩, now.2⟩

/-- For a live number the only extra separation to check is below
the table. A write above the table would have ended the reference. -/
theorem table_apart {w : EntriesWord} (spared : Spares p y (some w.held))
    (below : (w.map.below [Layout.lengths]).covers p = false) :
    p.overlaps (w.map.below [Layout.lengths]) = false := by
  rw [Place.overlaps, below, Bool.or_false]
  apply Bool.eq_false_iff.mpr
  intro above
  have cov : (w.map.below [Layout.lengths]).covers w.place = true := by
    refine covers_iff.mpr ⟨rfl, [w.count], ?_⟩
    simp [Place.below, EntriesWord.place]
  have eq := spared.held w.held rfl w.place List.mem_cons_self (covers_through above cov)
  rw [eq] at below
  cases cov.symm.trans below

theorem LocalLength.put {A : Place → σ.Ty → Prop} {tg : RefTarget} {h : Held}
    (was : LocalLength σ st v s A tg h ty) (laws : StateLaws σ) (al : Aligned σ s A) {tp : σ.Ty}
    (led : Reached σ s A p tp) (edit : s.put p y = some t) (gone : y = none → kind = .consumed)
    (kept : h.endedBy (kind.event p) = false) : LocalLength σ st v t (Spared p A) tg h ty := by
  obtain ⟨q, ks, rfl⟩ := was.ref
  obtain ⟨_, w, eq, _⟩ := length_word laws was.mark was.other was.hit
  obtain ⟨rfl, rfl⟩ := Held.ref.inj eq
  have beside := was.table w rfl
  have spares := spares_of_event gone kept
  have off := table_apart (w := w) spares (beside p tp led)
  obtain ⟨l, none_, settled⟩ := was.saved
  refine ⟨was.mark, was.other, (length_put was.mark was.other was.hit laws al led edit gone kept off ?_).1,
    was.outside, was.recorded, fun z eq => ?_, l, none_, settled_put laws al led edit spares settled⟩
  · exact fun ne r ver u g hp hr ht hb z hz over =>
      settled.base ne r ver u g hp hr ht hb z hz ⟨w.place, List.mem_cons_self, over⟩
  · obtain rfl := MapPaths.held_inj (show z.held = w.held from eq)
    refine wordlike_put led edit beside ?_
    intro above
    simp [Place.overlaps, above] at off

/-- A write in another store root leaves the length as it was. -/
theorem LocalLength.put_outside {A : Place → σ.Ty → Prop} {tg : RefTarget} {h : Held}
    (was : LocalLength σ st v s A tg h ty) (laws : StateLaws σ) {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    (al : Aligned σ s A) {tp : σ.Ty} (led : Reached σ s A p tp) (edit : s.put p y = some t)
    (apart : ∀ z, z ∈ anchors h ∨ z ∈ heldPlaces h → z.root ≠ p.root) : LocalLength σ st v t (Spared p A) tg h ty := by
  have tables := was.tables (t := t)
  obtain ⟨q, ks, rfl⟩ := was.ref
  have off := apart q (.inl List.mem_cons_self)
  have sep : ∀ z : Place, z.root = q.root → p.overlaps z = false := by
    intro z hz
    simp only [Place.overlaps, Bool.or_eq_false_iff]
    exact ⟨Bool.eq_false_iff.mpr (fun h => off (hz.symm.trans (covers_iff.mp h).1)),
      Bool.eq_false_iff.mpr (fun h => off (hz.symm.trans (covers_iff.mp h).1.symm))⟩
  obtain ⟨l, none_, settled⟩ := was.saved
  have now := length_shared_root laws cover (s := s) (t := t) (fun _ _ eq _ above =>
    ownedAt_put edit (sep _ ((covers_iff.mp above).1.trans eq))) tables was.mark was.other was.hit
  refine ⟨was.mark, was.other, now.1, was.outside, was.recorded, fun w eq => ?_, l, none_,
    settled_put laws al led edit (spares_apart apart) settled⟩
  have root : w.map.root = q.root := by change w.place.root = q.root; rw [(Held.ref.inj eq).1]
  exact wordlike_put led edit (was.table w eq) (fun over => (off (root.symm.trans (covers_iff.mp over).1)).elim)

theorem TracksEither.put {A : Place → σ.Ty → Prop} (was : TracksEither st v s A x)
    (laws : StateLaws σ) (al : Aligned σ s A) {tp : σ.Ty} (led : Reached σ s A p tp)
    (edit : s.put p y = some t) (gone : y = none → kind = .consumed)
    (kept : ∀ h, contentIn (evalAll σ v st) x = some h → h.endedBy (kind.event p) = false)
    : TracksEither st v t (Spared p A) x := by
  rcases was with ⟨ordinary, runs⟩ | ⟨addr, keys, value, number⟩ | here
  · exact .inl ⟨tracked_put laws al led edit (fun h eq => spares_of_event gone (kept h eq)) ordinary,
      runs.change fun m es ks eq _ _ _ _ _ safe => safe.put edit ((spares_of_event gone (kept _ eq)).run _ _ _ rfl)⟩
  rotate_left
  · exact .inr (.inr (here.map fun _ h _ content was => was.put laws al led edit gone (kept h content)))
  refine .inr (.inl ⟨addr, keys, value, fun u ty typed ref known => ?_⟩)
  obtain ⟨sel, counted⟩ := number u ty typed ref known
  have word : ∃ w : EntriesWord, w.held = .ref addr keys := by
    obtain ⟨_, _, mark, other, hit⟩ := sel
    obtain ⟨_, w, eq, _⟩ := length_word laws mark other hit
    exact ⟨w, eq⟩
  obtain ⟨w, eq⟩ := word
  obtain ⟨rfl, rfl⟩ := Held.ref.inj eq
  have ⟨tg, one, _⟩ := sel
  have info := counted tg (by rw [one]; exact List.mem_cons_self)
  have beside := info.2 w rfl
  have below := beside p tp led
  have survives := kept w.held value
  have off := table_apart (w := w) (spares_of_event gone survives) below
  refine ⟨(sel.put (w := w) laws al led edit gone survives
    off ?_).1, fun other mem => ⟨(counted other mem).1, fun z eq => ?_⟩⟩
  · intro other same ne
    exact (ne (counted other (by rw [same]; exact List.mem_cons_self)).1.1).elim
  · obtain rfl := MapPaths.held_inj (show z.held = w.held from eq)
    refine wordlike_put led edit beside ?_
    intro above
    simp [Place.overlaps, above] at off

open StateProof.Growing

theorem aliveNumbers_put (laws : StateLaws σ) {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place) {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) (same : a.sameBut b) {A : Place → σ.Ty → Prop} (al : AliveNumbers S u a A)
    (types : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty)
    {p : Place} {tp : σ.Ty} (led : Reached σ a.store A p tp) {y : Option Held} (put : a.store.put p y = some b.store)
    {written : String} (apart : PlaceApart S a written p) {k : WriteKind} (gone : y = none → k = .consumed)
    (hist : historyAfter S a b p y (k.event p) = true)
    (entries : ∀ x, T.rootVer x = some (entryVerName x) → S.has (entryVerName x) = true →
      S.rootVer x = some (entryVerName x))
    (stay : ∀ r ver, (r, ver) ∈ S.roots → ∃ ver', (r, ver') ∈ T.roots)
    (roots : ∀ r ver, (r, ver) ∈ T.roots → ((r, ver) ∈ S.roots ∧ r ≠ written) ∨
      (S.has ver = false ∧ (∃ old, (r, old) ∈ S.roots ∧ S.tyOf old = T.tyOf ver) ∧
        BoundWith σ T w (TracksEither T w b.store (Spared p A)) r ver))
    :
    AliveNumbers T w b (Spared p A) := by
  refine aliveWith_put laws wS wT sub formals keeps took place cover same al types led put apart gone hist
    entries stay roots (fun _ => Inactive.either) ?_
  intro x has kept was
  exact (was.put laws al.aligned led put gone kept).extend wS wT sub formals keeps took
    (fun _ _ => by rw [place]) has (fun tg _ _ _ _ => types tg.root)


/-- Storing a new reference in a binding can change the binding itself.
The source's root is separate even when a selector mentions that binding. -/
theorem TracksEither.put_outside {A : Place → σ.Ty → Prop} (was : TracksEither st v s A x)
    (laws : StateLaws σ) {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    (al : Aligned σ s A) {tp : σ.Ty} (led : Reached σ s A p tp) (put : s.put p y = some t)
    (apart : ∀ h, contentIn (evalAll σ v st) x = some h →
      ∀ z, z ∈ anchors h ∨ z ∈ heldPlaces h → z.root ≠ p.root) :
    TracksEither st v t (Spared p A) x := by
  rcases was with ⟨ordinary, runs⟩ | ⟨q, ks, value, number⟩ | here
  · exact .inl ⟨tracked_put laws al led put (fun h eq => spares_apart (apart h eq)) ordinary,
      runs.change fun m es ks eq _ _ _ _ _ safe => safe.put put ((spares_apart (y := y) (apart _ eq)).run _ _ _ rfl)⟩
  rotate_left
  · exact .inr (.inr (here.map fun _ h _ content was => was.put_outside laws cover al led put (apart h content)))
  have off := apart _ value q (.inl List.mem_cons_self)
  have sep : ∀ z : Place, z.root = q.root → p.overlaps z = false := by
    intro z hz
    simp only [Place.overlaps, Bool.or_eq_false_iff]
    exact ⟨Bool.eq_false_iff.mpr (fun h => off (hz.symm.trans (covers_iff.mp h).1)),
      Bool.eq_false_iff.mpr (fun h => off (hz.symm.trans (covers_iff.mp h).1.symm))⟩
  refine .inr (.inl ⟨q, ks, value, fun u ty typed ref known => ?_⟩)
  obtain ⟨⟨tg, one, mark, other, hit⟩, info⟩ := number u ty typed ref known
  have tables : TablesKept s t (.ref q ks) := by
    intro z eq map here inside
    have root : z.map.root = q.root := by change z.place.root = q.root; rw [(Held.ref.inj eq).1]
    exact table_of_put put (sep _ root) z rfl map here inside
  have now := length_shared_root laws cover (s := s) (t := t) (fun _ _ eq _ above =>
    ownedAt_put put (sep _ ((covers_iff.mp above).1.trans eq))) (fun _ _ _ _ _ _ => tables) mark other hit
  refine ⟨⟨tg, one, mark, other, now.1⟩, fun z mem => ⟨(info z mem).1, fun w eq => ?_⟩⟩
  have root : w.map.root = q.root := by change w.place.root = q.root; rw [(Held.ref.inj eq).1]
  exact wordlike_put led put ((info z mem).2 w eq) (fun over => (off (root.symm.trans (covers_iff.mp over).1)).elim)

end Kernel.DescribeProof.HeldReferences
