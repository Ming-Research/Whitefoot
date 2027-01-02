module

public import Whitefoot.DescribeProof.HeldReferences.NumberFlow
public import Whitefoot.DescribeProof.HeldReferences.Edges
public import Whitefoot.DescribeProof.HeldReferences.NumberBase
public import Whitefoot.DescribeProof.HeldReferences.TypedOpen
public import Whitefoot.DescribeProof.HeldReferences.Apart
public import Whitefoot.DescribeProof.HeldReferences.Named
public import Whitefoot.DescribeProof.HeldReferences.ProjectedNumbers

/-! # The length of a selection from a map the function itself reaches

The map of such a selection lies at or below the place its target's path
names, which the store holds and the path's steps lead to. The path is kept
as it is kept for an ordinary reference that a header saved below a cover:
both know only a prefix of the place. The number itself is kept by the
check of the map's table.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads Kernel.WaysKept

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s t : Store}
  {A B : Place → σ.Ty → Prop} {x : String} {tg : RefTarget} {h : Held} {ty : σ.Ty}

/-- The target as a header saves it below a cover that says it has lengths. -/
def underLengths (tg : RefTarget) (l : HeaderLoc) : RefTarget :=
  { tg with capture := .saved l, entriesLength := false, lengths := true }

theorem underLengths_alike {T : State σ} {w : SValuation} (alike : TargetAlike st T v w tg) (l : HeaderLoc) :
    TargetAlike st T v w (underLengths tg l) := by
  refine ⟨alike.place, alike.ver, alike.formal, alike.parent, alike.path, fun y mem => ?_, alike.passed⟩
  simp [underLengths, Capture.operands, Capture.positions, Capture.parent?] at mem

/-- What is known of a length of selected entries whose map is none of the
projection a formal captured.

- `hit`: the check of the target finds the number in the map's table.
- `outside`: the map is not the one a formal's own run was selected in.
- `table`: no place the activation writes leads into the table.
- `saved`: the path's steps are kept as those of a saved reference are. -/
structure LocalLength (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop)
    (tg : RefTarget) (h : Held) (ty : σ.Ty) : Prop where
  mark : tg.entriesLength = true
  other : tg.capture ≠ .plain
  hit : targetAt σ st v s tg h ty = true
  outside : ∀ z : EntriesWord, z.held = h → Outside st v tg z.map
  recorded : tg.projection = st.projectionOf tg.root
  table : ∀ z : EntriesWord, z.held = h → Wordlike σ s A (z.map.below [Layout.lengths])
  saved : ∃ l : HeaderLoc, l.mode = none ∧ Settled σ st v s A (underLengths tg l) h ty

theorem LocalLength.ref (was : LocalLength σ st v s A tg h ty) : ∃ q ks, h = .ref q ks := by
  obtain ⟨l, none_, settled⟩ := was.saved
  exact one_place settled.at_ (by simp [underLengths, Capture.isRun, Capture.mode?, none_])

theorem LocalLength.counted (was : LocalLength σ st v s A tg h ty) : CountedPath σ st v tg.path := by
  obtain ⟨_, _, settled⟩ := was.saved
  exact settled.fixed.counted

theorem LocalLength.typed (was : LocalLength σ st v s A tg h ty) (laws : StateLaws σ) : ReferentThere σ s ty h := by
  obtain ⟨q, ks, rfl⟩ := was.ref
  exact length_typed laws was.mark was.other was.hit

/-- The length of a selection the activation formed has no captured elements
to compare its table with. -/
theorem LocalLength.tables (was : LocalLength σ st v s A tg h ty) : OwnTables st v s t tg h := by
  intro c g proj cap nil apart z eq
  obtain ⟨g', cap', holds⟩ := was.outside z eq nil c proj
  obtain rfl := Option.some.inj (cap'.symm.trans cap)
  obtain ⟨_, es, _, rfl, covered⟩ := Held.holds_range holds
  obtain ⟨y, hy, over⟩ := List.any_eq_true.mp covered
  exact absurd over (Bool.eq_false_iff.mp (apart z eq y hy))

theorem LocalLength.move {T : State σ} {w : SValuation} (was : LocalLength σ st v s A tg h ty)
    (alike : TargetAlike st T v w tg) : LocalLength σ T w s A tg h ty := by
  obtain ⟨l, none_, settled⟩ := was.saved
  exact ⟨was.mark, was.other, (alike.at_ s h ty).trans was.hit, fun z eq => (was.outside z eq).move alike,
    was.recorded.trans alike.proj.symm, was.table, l, none_, settled_move (underLengths_alike alike l) settled⟩

theorem LocalLength.cond (was : LocalLength σ st v s A tg h ty) (c : Cond) :
    LocalLength σ st v s A { tg with cond := c } h ty := by
  obtain ⟨l, none_, settled⟩ := was.saved
  exact ⟨was.mark, was.other, was.hit, was.outside, was.recorded, was.table, l, none_, settled_cond settled c⟩

theorem LocalLength.shared (was : LocalLength σ st v s A tg h ty) (laws : StateLaws σ) {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) (same : Shared (coverPlaces σ st v a) s t)
    (inside : ∀ x tx, A x tx → ∃ y ∈ coverPlaces σ st v a, y.covers x = true) : LocalLength σ st v t A tg h ty := by
  have tables := was.tables (t := t)
  obtain ⟨q, ks, rfl⟩ := was.ref
  obtain ⟨l, none_, settled⟩ := was.saved
  exact ⟨was.mark, was.other, (length_shared laws cover same tables was.mark was.other was.hit).1, was.outside,
    was.recorded, fun z eq => wordlike_shared same inside (was.table z eq), l, none_, settled_shared cover same inside settled⟩

theorem LocalLength.more (was : LocalLength σ st v s A tg h ty) (sub : ∀ x tx, A x tx → B x tx)
    (reach : ∀ x tx, B x tx → Reached σ s A x tx) : LocalLength σ st v s B tg h ty := by
  obtain ⟨l, none_, settled⟩ := was.saved
  refine ⟨was.mark, was.other, was.hit, was.outside, was.recorded, fun z eq => ?_, l, none_, settled_more sub reach settled⟩
  rintro y ty ⟨u, tu, one, way⟩
  obtain ⟨z', tz, two, first⟩ := reach u tu one
  exact was.table z eq y ty ⟨z', tz, two, ledFrom_trans first way⟩

/-- Fewer places, where the path's steps are kept among them, lead into no more tables. -/
theorem LocalLength.within (was : LocalLength σ st v s A tg h ty) (sub : ∀ y ty, B y ty → A y ty)
    (keep : ∀ l, Settled σ st v s A (underLengths tg l) h ty → Settled σ st v s B (underLengths tg l) h ty) :
    LocalLength σ st v s B tg h ty := by
  obtain ⟨l, none_, settled⟩ := was.saved
  refine ⟨was.mark, was.other, was.hit, was.outside, was.recorded, fun z eq => ?_, l, none_, keep l settled⟩
  rintro y ty ⟨u, tu, one, way⟩
  exact was.table z eq y ty ⟨u, tu, sub _ _ one, way⟩

/-- The check of a length finds it at or below the place the target's path names, so
the target resolves as that of a saved reference does. -/
theorem under_hit {q : Place} {ks : List Place} (outside : ∀ z : EntriesWord, z.held = .ref q ks → Outside st v tg z.map)
    (mark : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (hit : targetAt σ st v s tg (.ref q ks) ty = true) (l : HeaderLoc) (none_ : l.mode = none) :
    targetAt σ st v s (underLengths tg l) (.ref q ks) ty = true := by
  obtain ⟨p, k, b, hp, hr, hv, ht, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v st) (tyOf := st.tyOf) hit (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rcases source with ⟨plain, _⟩ | ⟨_, _, no, _⟩ | ⟨_, _, _, _, parent, hb, check⟩ | ⟨_, _, _, _, _, no, _⟩
  · exact absurd plain other
  · cases mark.symm.trans no
  rotate_left
  · cases mark.symm.trans no
  obtain ⟨m, named, number⟩ := (Option.any_eq_true _ _).mp check
  have over : m.covers q = true := by
    unfold numberAt at number
    exact (Bool.and_eq_true_iff.mp number).1
  have inside : Inside st (underLengths tg l) p parent q := by
    change ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome = true
    unfold State.rangeSource RangeSource.versionPath
    cases proj : st.projectionOf tg.root with
    | none =>
      have above : p.covers q = true := by
        by_cases nil : tg.path = []
        · rw [ite_eq_left (List.isEmpty_iff.2 nil)] at named
          rw [Option.some.inj named]
          exact over
        · rw [ite_eq_right fun e => nil (List.isEmpty_iff.1 e)] at named
          obtain ⟨y, hy, upper⟩ := source_covers named
          rw [proj] at hb
          have eq := Option.some.inj hb
          have mem := places_held hy
          rw [← eq] at mem
          rw [← List.mem_singleton.1 mem]
          exact covers_through upper over
      simp [above, guard]
    | some c =>
      have held : parent.holds q = true := by
        by_cases nil : tg.path = []
        · obtain ⟨z, same, _, _⟩ := number_word number
          obtain ⟨g, cap, holds⟩ := outside z same nil c proj
          rw [proj] at hb
          have here : contentIn (evalAll σ v st) c = some parent := hb
          rw [← Option.some.inj (cap.symm.trans here)]
          exact holds_word same holds
        · rw [proj, show tg.path.isEmpty = false from Bool.eq_false_iff.2 fun e => nil (List.isEmpty_iff.1 e)] at number
          exact numberAt_inside number
      obtain ⟨_, es, _, rfl, covered⟩ := Held.holds_range held
      obtain ⟨y, hy, upper⟩ := List.any_eq_true.mp covered
      dsimp only
      cases found : es.find? fun y : Place => y.covers q with
      | none => exact absurd upper (List.find?_eq_none.mp found y hy)
      | some y => simp
  exact (targetAt_iff (tg := underLengths tg l) hp hr hv ht hb rfl).2
    (.inr (.inl ⟨rfl, by simp [underLengths, Capture.isRun, Capture.mode?, none_], ⟨m, named, over⟩, inside⟩))

/-- The target of a reference that is no run selects one place. -/
theorem single_target {q : Place} {ks : List Place} (hit : targetAt σ st v s tg (.ref q ks) ty = true) :
    tg.capture.mode? = none := by
  obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v st) (tyOf := st.tyOf) hit (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have run := source.ref_kind
  unfold Capture.isRun at run
  cases kind : tg.capture.mode? with
  | none => rfl
  | some m =>
    rw [kind] at run
    cases run

theorem LocalLength.single (was : LocalLength σ st v s A tg h ty) : tg.capture.mode? = none := by
  obtain ⟨q, ks, rfl⟩ := was.ref
  exact single_target was.hit

/-- The place of a reference that does not resolve by its target's path alone lies in its root. -/
theorem settled_inside {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {q : Place} {ks : List Place}
    (settled : Settled σ st v s A tg (.ref q ks) ty) (other : tg.capture ≠ .plain) :
    ∃ p parent, v.place tg.root = some p ∧ parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent ∧
      Inside st tg p parent q := by
  obtain ⟨p, k, b, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  refine ⟨p, parent, hp, hb, ?_⟩
  rcases way with ⟨plain, _⟩ | ⟨_, _, _, inside⟩ | ⟨_, _, _, g, _, _, _, _, sel, kind⟩
  · exact absurd plain other
  · exact inside
  have stand := stand_of cover hp hr ht hb
  obtain ⟨y, hy, over⟩ := source_covers sel
  have above : Inside st tg p parent y.1 := by
    rcases kind with ⟨_, _, _, rfl, run, _⟩ | ⟨q', _, rfl, _, inside⟩
    · exact (run.each _ (places_held hy)).2
    · have same : y.1 = q' := List.mem_singleton.mp (places_held hy)
      rw [same]
      exact inside
  obtain ⟨z, hz, more⟩ := (inside_iff stand).mp above
  exact (inside_iff stand).mpr ⟨z, hz, covers_through more over⟩

theorem LocalLength.inside {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {q : Place} {ks : List Place}
    (was : LocalLength σ st v s A tg (.ref q ks) ty) :
    ∃ p parent, v.place tg.root = some p ∧ parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent ∧
      Inside st tg p parent q := by
  obtain ⟨l, _, settled⟩ := was.saved
  exact settled_inside (tg := underLengths tg l) cover settled (by simp [underLengths])

/-- A call that keeps the number's check, and the tags above its place, keeps the length. -/
theorem LocalLength.returned (was : LocalLength σ st v s A tg h ty) (now : targetAt σ st v t tg h ty = true)
    (tags : ∀ x ∈ heldPlaces h, TagsAbove s t x) : LocalLength σ st v t (UnchangedAbove s t A) tg h ty := by
  obtain ⟨q, ks, rfl⟩ := was.ref
  obtain ⟨l, none_, settled⟩ := was.saved
  refine ⟨was.mark, was.other, now, was.outside, was.recorded, fun z eq => ?_, l, none_,
    settled_return settled (under_hit was.outside was.mark was.other now l none_) tags tags⟩
  have above : (z.map.below [Layout.lengths]).covers q = true := by
    rw [← (Held.ref.inj eq).1]
    exact covers_iff.mpr ⟨rfl, [z.count], by simp [Place.below, EntriesWord.place]⟩
  rintro d td ⟨x, tx, hx, path, rfl, way⟩
  apply Bool.eq_false_iff.mpr
  intro over
  obtain ⟨dest, tp, lead, hdest⟩ := reached_prefix ((tags q List.mem_cons_self).upper above) way x rfl over
  cases (was.table z eq dest tp ⟨x, tx, hx.1, lead⟩).symm.trans hdest

/-- A length whose place lies in no store root that changes is kept. -/
theorem LocalLength.off (was : LocalLength σ st v s A tg h ty) (laws : StateLaws σ) {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {r : Root} (agree : AgreeOff r s t)
    (same : ∀ x tx, x.root ≠ r → (B x tx ↔ A x tx))
    (off : ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → x.root ≠ r) : LocalLength σ st v t B tg h ty := by
  have tables := was.tables (t := t)
  obtain ⟨q, ks, rfl⟩ := was.ref
  obtain ⟨l, none_, settled⟩ := was.saved
  have root : q.root ≠ r := off q (.inl List.mem_cons_self)
  have now := length_shared_root laws cover (fun y _ eq x over =>
    agree.owned fun e => root (eq.symm.trans ((covers_iff.1 over).1.symm.trans e))) tables was.mark was.other was.hit
  refine ⟨was.mark, was.other, now.1, was.outside, was.recorded, fun z eq => ?_, l, none_,
    settled_off agree same off settled⟩
  have here : z.map.root = q.root := by change z.place.root = q.root; rw [(Held.ref.inj eq).1]
  exact wordlike_off agree (fun y ty ne => (same y ty ne).1) (fun e => root (here.symm.trans e)) (was.table z eq)

/-- Where a run of entries is taken through a formal's own run, its map lies in one of
that run's elements. -/
theorem run_within {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {m : Place} {es ks : List Place}
    (settled : Settled σ st v s A tg (.range ⟨m, none⟩ es ks) ty) (outside : Outside st v tg m) :
    ∀ c, st.projectionOf tg.root = some c → ∃ g, contentIn (evalAll σ v st) c = some g ∧ g.holds m = true := by
  intro c proj
  by_cases nil : tg.path = []
  · exact outside nil c proj
  obtain ⟨p, k, b, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have stand := stand_of cover hp hr ht hb
  obtain ⟨q, known, above⟩ := way_above stand way
  have over : q.covers m = true := above m (List.mem_singleton.2 rfl)
  unfold pathPlace at known
  rw [ite_eq_right fun e => nil (List.isEmpty_iff.1 e)] at known
  obtain ⟨y, hy, up⟩ := source_covers known
  rw [proj] at hb
  refine ⟨parent, hb, ?_⟩
  rcases stand.kind with ⟨none_, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
  · rw [proj] at none_
    cases none_
  · exact List.any_eq_true.mpr ⟨y.1, places_held hy, covers_through up over⟩

/-- The entries selected in the map that a settled reference refers to have the root of that
reference's target. -/
theorem LocalRoot.ofMap (laws : StateLaws σ) {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {tg' : RefTarget}
    {p : Place} {ms : List Place} {el : σ.Ty} (settled : Settled σ st v s A tg (.ref p ms) ty) (entry : σ.entry ty = some el)
    (root : tg'.root = tg.root) (path : tg'.path = tg.path) (proj : tg'.projection = st.projectionOf tg.root) :
    LocalRoot σ st v tg' p := by
  obtain ⟨_, _, _, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have stand := stand_of cover hp hr ht hb
  have own : tg.projection = st.projectionOf tg.root := by
    rcases settled.fixed.proj with ⟨⟨m, formal⟩, _⟩ | one
    · rcases way with ⟨one, _⟩ | ⟨one, _⟩ | ⟨_, _, _, _, one, _⟩ <;> rw [formal] at one <;> cases one
    · exact one
  refine ⟨?_, by rw [proj, root], ?_⟩
  · intro _ c found
    rw [root] at found
    obtain ⟨y, hy, over⟩ := (inside_iff stand).mp (way_inside stand way)
    rw [found] at hb
    refine ⟨parent, hb, ?_⟩
    rcases stand.kind with ⟨none_, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
    · rw [found] at none_
      cases none_
    · exact List.any_eq_true.mpr ⟨y, hy, over⟩
  · intro t r here
    rcases settled.fixed.sunk p ms rfl t r ((past_alike root path (proj.trans own.symm) p).symm.trans here) with
      ⟨_, same⟩ | ⟨_, one⟩
    · rw [same]
      exact .inl (laws.entry_alone _ _ entry).1
    · exact one

/-- The target of the length of a run of entries that `par` has. -/
def lengthPart (st : State σ) (par ver : String) (tg : RefTarget) : RefTarget :=
  { tg with ver, capture := .element par [.field "len"], projection := st.projectionOf tg.root, entriesLength := true }

/-- What a root's paths start from and lies above a part of a selected map is above the map. -/
private theorem parent_over_map {p q m x : Place} {baseTy : σ.Ty} {parent : Held}
    (stand : Stand σ st v tg.root p baseTy parent) (known : pathPlace σ st v s tg p baseTy parent = some q)
    (over : q.covers m = true) (inside : (!(st.projectionOf tg.root).isSome || parent.holds m) = true)
    (below : m.covers x = true) {y : Place} (mem : y ∈ heldPlaces parent) (up : y.covers x = true) :
    y.covers m = true := by
  rcases stand.kind with ⟨_, ks, rfl⟩ | ⟨c, b, es, ks, proj, rfl, apart⟩
  · rw [List.mem_singleton.1 mem]
    unfold pathPlace at known
    by_cases nil : tg.path = []
    · rw [ite_eq_left (List.isEmpty_iff.2 nil)] at known
      rw [Option.some.inj known]
      exact over
    rw [ite_eq_right fun e => nil (List.isEmpty_iff.1 e)] at known
    exact covers_through (selected_covers known) over
  · rw [proj] at inside
    obtain ⟨w, hw, above⟩ := List.any_eq_true.1 (show (es.any fun z : Place => z.covers m) = true from inside)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (show y ∈ es from mem)
    have same := placesApart_index apart hi hj (covers_through above below) up
    rw [same, hj] at hi
    rw [Option.some.inj hi]
    exact above

/-- The length of a run of entries whose map the function itself reaches. -/
theorem LocalLength.ofRun (laws : StateLaws σ) {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {word : EntriesWord}
    {es : List Place} (settled : Settled σ st v s A tg (.range ⟨word.map, none⟩ es word.keys) ty)
    (root : LocalRoot σ st v tg word.map) (safe : MapSafe σ s A word.map)
    (table : (ownedAt s word.map).any word.inMap = true) {par : String}
    (content : contentIn (evalAll σ v st) par = some (.range ⟨word.map, none⟩ es word.keys))
    (typed : (st.tyOf par).bind σ.referent = some ty)
    (view : EntriesWord.ofView σ ty (.range ⟨word.map, none⟩ es word.keys) [.field "len"] = some word) (ver : String) :
    LocalLength σ st v s A (lengthPart st par ver tg) word.held (σ.int 64 false) := by
  obtain ⟨p, k, b, parent, hp, hr, hv, ht, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have stand := stand_of cover hp hr ht hb
  obtain ⟨q, known, above⟩ := way_above stand way
  have over : q.covers word.map = true := above word.map (List.mem_singleton.2 rfl)
  have below : q.covers word.place = true := covers_through over (ov_covers_below _ _)
  obtain ⟨_, _, _, bound, _⟩ := view_count view
  have inside : (!(st.projectionOf tg.root).isSome || parent.holds word.map) = true := by
    cases proj : st.projectionOf tg.root with
    | none => rfl
    | some c =>
      obtain ⟨g, cap, holds⟩ := run_within cover settled root.outside c proj
      rw [proj] at hb
      have here : contentIn (evalAll σ v st) c = some parent := hb
      rw [← Option.some.inj (cap.symm.trans here), holds]
      rfl
  have number : numberAt σ s (st.projectionOf tg.root).isSome tg.path.isEmpty parent (pathTy σ b tg.path) word.held
      word.place q = true := by
    unfold numberAt
    exact Bool.and_eq_true_iff.mpr ⟨below, Bool.or_eq_true_iff.mpr (.inr ((Option.any_eq_true _ _).mpr
      ⟨word, MapPaths.ofHeld_held bound, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, table⟩, over⟩, inside⟩⟩))⟩
  have found : (pathPlace σ st v s tg p b parent).any (numberAt σ s (st.projectionOf tg.root).isSome tg.path.isEmpty
      parent (pathTy σ b tg.path) word.held word.place) = true :=
    (Option.any_eq_true _ _).mpr ⟨q, known, number⟩
  unfold pathPlace at found
  have hit : targetAt σ st v s (lengthPart st par ver tg) word.held (σ.int 64 false) = true := by
    simpa [lengthPart, targetAt, hp, hr, hv, ht, hb, content, typed, view, laws.same_ty_refl, Capture.isSaved, EntriesWord.held]
      using found
  have outer : ∀ z : EntriesWord, z.held = .ref word.place word.keys → Outside st v (lengthPart st par ver tg) z.map := by
    intro z eq
    rw [MapPaths.held_inj (show z.held = word.held from eq)]
    exact root.outside
  have beside := safe.wordlike laws
  let l : HeaderLoc := { root := tg.root, steps := [], cover := true }
  refine ⟨rfl, by simp [lengthPart], hit, outer, rfl, fun z eq => ?_, l, rfl,
    under_hit outer rfl (by simp [lengthPart]) hit l rfl, ?_, ?_, ?_, ?_, .inr rfl, ?_, ?_, ?_, ?_, ?_, settled.fixed.counted, rfl⟩
  · rw [MapPaths.held_inj eq]
    exact beside
  · intro x mem
    rw [List.mem_singleton.1 mem]
    refine .inr ⟨wordlike_below beside (covers_iff.mpr ⟨rfl, [word.count], by simp [Place.below, EntriesWord.place]⟩), ?_, ?_⟩
    · intro u n eq _
      have path : (word.map.path ++ [Layout.lengths]) ++ [word.count] = u.path ++ [n] := by
        have paths : word.map.path ++ [Layout.lengths, word.count] = u.path ++ [n] := congrArg Place.path eq
        rw [← paths]
        simp
      have start := (List.append_inj' path rfl).1
      have same : u = word.map.below [Layout.lengths] := by
        have root := congrArg Place.root eq
        change word.map.root = u.root at root
        cases u
        simp only at root start
        rw [← root, ← start]
        rfl
      rw [same]
      exact beside
    · refine ⟨?_, laws.count_words.typed⟩
      intro tag path el step
      cases step with
      | field _ _ _ h => rw [laws.int_no_field] at h; cases h
      | payload _ _ _ _ _ _ h => rw [laws.int_no_payload] at h; cases h
      | slot _ _ h => rw [laws.int_no_element] at h; cases h
      | entry _ _ h => rw [laws.int_no_entry] at h; cases h
  · exact fun _ _ _ => .inr ⟨rfl, by simp [underLengths], word.place, word.keys, rfl⟩
  · intro p' ver' b' parent' hp' hr' ht' hb' y mem up
    obtain ⟨x, hx, up⟩ := up
    have eq : x = word.place := hx.elim List.mem_singleton.1 List.mem_singleton.1
    rw [eq] at up
    obtain rfl := Option.some.inj (hp.symm.trans hp')
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact settled.base p k b parent hp hr ht hb y mem ⟨word.map, .inl (List.mem_singleton.2 rfl),
      parent_over_map stand known over inside (ov_covers_below _ _) (places_held mem) up⟩
  · intro _ _ _ _ eq
    simp [underLengths] at eq
  · intro _ _ _ eq
    simp [EntriesWord.held] at eq
  · intro _ _ _ eq
    simp [EntriesWord.held] at eq
  · intro _ _ _ _ _ eq
    simp [underLengths] at eq
  · intro _ _ _ eq
    simp [EntriesWord.held] at eq
  · intro z zs eq el r past
    have place : word.place = z := (Held.ref.inj eq).1
    rw [← place] at past
    have past := (past_alike (t' := underLengths (lengthPart st par ver tg) l) (t := tg) rfl rfl root.recorded.symm
      word.place).symm.trans past
    rcases past_known laws stand root.recorded known with ⟨t, _, each⟩ | none_
    · obtain ⟨d, parts⟩ := covers_split over
      have here := each d
      have path : word.place = ⟨q.root, q.path ++ (d ++ [Layout.lengths, word.count])⟩ := by
        unfold EntriesWord.place
        rw [parts]
        simp [Place.below]
      rw [← parts] at here
      rw [path, each] at past
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj past)
      exact .inr ⟨by simp, (root.sunk _ _ here).imp id fun some_ => slot_below some_ _⟩
    · rw [none_] at past
      cases past

/-- The name holds a length of selected entries whose map the activation
itself reaches. -/
def TracksLocal (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) :
    Prop :=
  ∀ h t ty, contentIn (evalAll σ v st) x = some h → st.tyOf x = some t → σ.referent t = some ty →
    st.placesKnown x = true → ∃ tg,
      (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧
        LocalLength σ st v s A tg h ty

theorem TracksLocal.map (was : TracksLocal σ st v s A x)
    (to_ : ∀ tg h ty, contentIn (evalAll σ v st) x = some h → LocalLength σ st v s A tg h ty →
      LocalLength σ st v t B tg h ty) : TracksLocal σ st v t B x := by
  intro h u ty content typed ref known
  obtain ⟨tg, one, here⟩ := was h u ty content typed ref known
  exact ⟨tg, one, to_ tg h ty content here⟩

theorem TracksLocal.selected (was : TracksLocal σ st v s A x) {h : Held} {u ty : σ.Ty}
    (content : contentIn (evalAll σ v st) x = some h) (typed : st.tyOf x = some u) (ref : σ.referent u = some ty)
    (known : st.placesKnown x = true) :
    SelectedSource σ st v s x h ty ∧ RunInSlots σ st v x h ∧
    ∀ tg ∈ (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)),
      CountedPath σ st v tg.path := by
  obtain ⟨tg, one, here⟩ := was h u ty content typed ref known
  obtain ⟨q, ks, rfl⟩ := here.ref
  refine ⟨⟨tg, one, here.hit⟩, (fun _ _ _ eq => nomatch eq), fun y mem => ?_⟩
  rw [one, List.mem_singleton] at mem
  subst y
  exact here.counted

theorem TracksLocal.typed (was : TracksLocal σ st v s A x) (laws : StateLaws σ) : TypedName st v s x := by
  intro h u ty content typed ref known
  obtain ⟨tg, _, here⟩ := was h u ty content typed ref known
  exact here.typed laws

theorem TracksLocal.extend {T : State σ} {w : SValuation} (was : TracksLocal σ st v s A x)
    (wf : st.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (formal : ∀ r, T.formal? r = st.formal? r)
    (keeps : KeepsInputs st v w) (took : w.took = v.took)
    (place : ∀ r, (st.rootVer r).isSome = true → w.place r = v.place r) (has : st.has x = true)
    (roots : ∀ tg h ty, contentIn (evalAll σ v st) x = some h → targetAt σ st v s tg h ty = true → ∀ k b,
      st.rootVer tg.root = some k → st.tyOf k = some b → ∃ k', T.rootVer tg.root = some k' ∧ T.tyOf k' = some b) :
    TracksLocal σ T w s A x := by
  intro h u ty content typed ref known
  rw [content_kept wf well sub keeps has] at content
  rw [tyOf_cases wf well sub (.inl has)] at typed
  rw [known_in wf well sub has] at known
  obtain ⟨tg, one, here⟩ := was h u ty content typed ref known
  obtain ⟨next, alike⟩ := target_move wf wf well (fun _ h => h) sub (fun _ => rfl) formal keeps took
    (place tg.root) has (roots tg _ _ content here.hit) one here.hit
  exact ⟨tg, next, here.move alike⟩

theorem TracksLocal.join {y j : String} {ins : List String} {i : Nat} {t : σ.Ty}
    (was : TracksLocal σ st v s A y) (wf : st.WellFormed = true)
    (took : v.took j = some i) (input : ins[i]? = some y)
    (node : (⟨x, .ver (.joined j ins), t⟩ : SNode σ) ∈ st.nodes)
    (types : st.tyOf x = st.tyOf y) : TracksLocal σ st v s A x := by
  intro h u ty content typed ref known
  have same := (node_content wf v node).trans (joined_content st v (evalAll σ v st) x t took input)
  obtain ⟨hy, active⟩ := joined_selected wf node input took (evalAll σ v st) known
  obtain ⟨tg, one, here⟩ := was h u ty (same.symm.trans content) (types.symm.trans typed) ref hy
  refine ⟨_, ?_, here.cond (⟨j, i⟩ :: tg.cond)⟩
  rw [active, one]
  rfl

theorem TracksLocal.atJoin {S J : State σ} (wS : S.WellFormed = true) (wJ : J.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ J.nodes) (formal : ∀ r, J.formal? r = S.formal? r)
    {j : String} (fresh : S.namesJoin j = false) (i : Nat) {v : SValuation} (a : ArrivalAt σ)
    {x : String} (has : S.has x = true) {A : Place → σ.Ty → Prop}
    (roots : ∀ tg : RefTarget, ∀ k b, S.rootVer tg.root = some k → S.tyOf k = some b →
      ∃ k', J.rootVer tg.root = some k' ∧ J.tyOf k' = some b)
    (was : TracksLocal σ S v a.store A x) : TracksLocal σ J (v.atJoin S a j i) a.store A x := by
  intro h t ty content typed ref known
  have keeps := Identities.keeps_atJoin fresh v a i
  rw [content_kept wS wJ sub keeps has] at content
  rw [tyOf_cases wS wJ sub (.inl has)] at typed
  rw [known_in wS wJ sub has] at known
  obtain ⟨tg, one, here⟩ := was h t ty content typed ref known
  have mem : tg ∈ S.targetsOf S.nodes.length x :=
    (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S))
      by rw [one]; exact List.mem_cons_self)).1
  have alike := target_alike wS wS wJ (fun _ h => h) sub (fun _ => rfl) formal keeps
    (targetsOf_ok (wellFormed_iff.1 wS) _ _ tg mem) (fun _ => rfl) (roots tg) here.hit
  exact ⟨tg, (selected_atJoin wS wJ sub fresh i v a has).trans one, here.move alike⟩

end Kernel.DescribeProof.HeldReferences
