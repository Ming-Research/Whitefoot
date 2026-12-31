module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayPaths
public import Whitefoot.DescribeProof.ReferentVersions.BackedgeCuts

/-! # What an overlay holds where the selected input and the store agree (#2263)

The input selected at a back edge differs from the entering version only at the
listed places. The overlay takes those places from the store. Above each
listed place is a declared path, where the input and the store hold the same.
So the overlay holds at every declared cut what the store does, also where the
cut leads to no part, or passes a value of another variant.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof DescribeProof

section Contents

variable {N R : PlaceSet} {o y z x : Owned}

/-- Nothing is listed, so nothing differs. -/
private theorem nothing_differs {a b : Owned} (diff : DiffersAt N R a b) :
    (∀ s, ¬ N s) → (∀ s, ¬ R s) → a = b := by
  induction diff with
  | named here => exact fun none _ => absurd here (none _)
  | same => exact fun _ _ => rfl
  | @parts N R hp t ps qs room one kids ih =>
    intro names rooms
    have len : ps.length = qs.length := room.resolve_right fun h => rooms _ h.1
    refine congrArg (Owned.agg hp t) (parts_ext ps qs len fun i => ?_)
    cases hu : (ps.get? i).join with
    | none => rw [(one i (names _)).1 hu]
    | some u =>
      cases hv : (qs.get? i).join with
      | none =>
        rw [(one i (names _)).2 hv] at hu
        cases hu
      | some v => rw [ih i u v hu hv (fun s => names _) (fun s => rooms _)]

/-- Above a path with no listed place on the way the second content has the
sequences of the first, no shorter. -/
private theorem reaches_over (diff : DiffersAt N R o z) (closed : ∀ r s, N r → N (r ++ s)) {q : Path}
    (above : ∀ r, r <+: q → r ≠ q → ¬ N (tagsTo (some o) r)) (reach : StateProof.Reaches o q) :
    StateProof.Reaches z q := by
  intro p i pre
  obtain ⟨hp, t, ps, held, lt⟩ := reach p i pre
  have off : ¬ placesBelow N (tagsTo (some o) p) [] := by
    have no := above p ((List.prefix_append p [i]).trans pre) fun eq => by
      have := pre.length_le
      rw [eq, List.length_append, List.length_singleton] at this
      omega
    simpa [placesBelow] using no
  have here := diff.at_ closed p
  unfold SlotDiffers at here
  rcases here.resolve_left off with ⟨none_, _⟩ | ⟨u, v, hu, hv, sub⟩
  · rw [held] at none_
    cases none_
  · rw [held] at hu
    cases hu
    obtain ⟨qs, rfl, room, _⟩ := sub.from_agg.resolve_left off
    refine ⟨hp, t, qs, hv, ?_⟩
    rcases room with h | ⟨_, h⟩ <;> omega

private theorem mix_part {u v w : Owned} (m : Mix o x z) {q : Path} (ho : o.at? q = some u)
    (hx : x.at? q = some v) (hz : z.at? q = some w) : Mix u v w := by
  have here := m.at q
  rw [ho, hx, hz] at here
  rcases here with e | e | ⟨a, b, c, ha, hb, hc, h⟩
  · cases e
    exact .left _ _
  · cases e
    exact .right _ _
  · cases ha
    cases hb
    cases hc
    exact h

/-- A path the entering version reaches with no listed place above it, where
the selected input and the store have one part. -/
structure Met (N : PlaceSet) (o y x : Owned) (q : Path) : Prop where
  reach : StateProof.Reaches o q
  above : ∀ r, r <+: q → r ≠ q → ¬ N (tagsTo (some o) r)
  same : ∃ b, y.at? q = some b ∧ x.at? q = some b

variable (closed : ∀ r s, N r → N (r ++ s)) (change : DiffersAt N R o y) (laid : DiffersAt N R o z)
  (takes : TakesAt N z x) (room : Roomy R z x) (mix : Mix o x z)

include closed change laid takes room mix

theorem Met.overlaid {q : Path} (met : Met N o y x q) : z.at? q = x.at? q := by
  obtain ⟨b, hy, hx⟩ := met.same
  have reach := reaches_over laid closed met.above met.reach
  have tags : tagsTo (some z) q = tagsTo (some o) q := tags_same laid q met.above
  by_cases named : N (tagsTo (some z) q)
  · exact takes q named reach (.of_value hx)
  have off : ¬ placesBelow N (tagsTo (some o) q) [] := by simpa [placesBelow, ← tags] using named
  have left := change.at_ closed q
  have right := laid.at_ closed q
  unfold SlotDiffers at left right
  rcases left.resolve_left off with ⟨_, none_⟩ | ⟨u, v, hu, hv, d⟩
  · rw [hy] at none_
    cases none_
  rcases right.resolve_left off with ⟨none_, _⟩ | ⟨u', w, hu', hw, l⟩
  · rw [hu] at none_
    cases none_
  cases Option.some.inj (hu.symm.trans hu')
  cases Option.some.inj (hy.symm.trans hv)
  obtain ⟨take, grow⟩ := restrict_overlay takes room reach hw hx
  rw [tags] at take grow
  rw [hw, hx, (mix_part mix hu hx hw).settled d l take grow]

/-- The overlay holds what the store does along any path where the selected
input does, given that a met path lies above each listed place. -/
theorem overlay_at {cut : Path}
    (named : ∀ r, N (tagsTo (some o) r) → ∃ q, q <+: r ∧ Met N o y x q)
    (below : (o.at? cut).isSome = true → ∀ s, N (tagsTo (some o) cut ++ s) ∨ R (tagsTo (some o) cut ++ s) →
      StateProof.Reaches o cut ∨ ∃ q, q <+: cut ∧ Met N o y x q)
    (same : y.at? cut = x.at? cut) : z.at? cut = x.at? cut := by
  have higher : ∀ q, q <+: cut → Met N o y x q → z.at? cut = x.at? cut := by
    rintro q ⟨r, rfl⟩ met
    rw [rel_at?_append, rel_at?_append x, met.overlaid closed change laid takes room mix]
  by_cases hit : N (tagsTo (some o) cut)
  · obtain ⟨q, pre, met⟩ := named cut hit
    exact higher q pre met
  have clear : ∀ r, r <+: cut → r ≠ cut → ¬ N (tagsTo (some o) r) := by
    rintro r ⟨s, rfl⟩ _ here
    apply hit
    rw [tagsTo_append]
    exact closed _ _ here
  have off : ¬ placesBelow N (tagsTo (some o) cut) [] := by simpa [placesBelow] using hit
  have left := change.at_ closed cut
  have right := laid.at_ closed cut
  unfold SlotDiffers at left right
  rcases left.resolve_left off with ⟨hu, hy⟩ | ⟨u, v, hu, hv, d⟩
  · rcases right.resolve_left off with ⟨_, hz⟩ | ⟨_, _, hu', _⟩
    · rw [hz, ← same, hy]
    · rw [hu] at hu'
      cases hu'
  rcases right.resolve_left off with ⟨none_, _⟩ | ⟨u', w, hu', hw, l⟩
  · rw [hu] at none_
    cases none_
  cases Option.some.inj (hu.symm.trans hu')
  by_cases some_ : ∃ s, N (tagsTo (some o) cut ++ s) ∨ R (tagsTo (some o) cut ++ s)
  · obtain ⟨s, here⟩ := some_
    rcases below (by rw [hu]; rfl) s here with reach | ⟨q, pre, met⟩
    · exact higher cut (List.prefix_refl _) ⟨reach, clear, v, hv, same.symm.trans hv⟩
    · exact higher q pre met
  have names : ∀ s, ¬ placesBelow N (tagsTo (some o) cut) s := fun s h => some_ ⟨s, .inl h⟩
  have rooms : ∀ s, ¬ placesBelow R (tagsTo (some o) cut) s := fun s h => some_ ⟨s, .inr h⟩
  rw [hw, ← same, hv, ← nothing_differs d names rooms, ← nothing_differs l names rooms]

end Contents

section Declared

variable {σ : StateSetting} {row : List RowEntry} {d : FormalReads} {ty : σ.Ty} {cs : List ChangedPlace}
  {o y x : Owned}

/-- The steps along fields and payloads divide wherever they are cut. -/
private theorem steps_prefix {projected : Bool} {t : σ.Ty} {P : SPath} {s : Tagged}
    (steps : TagSteps σ projected ty P s t) : (∀ x, SStep.index x ∉ P) → ∀ T, T <+: s →
      ∃ P1 u, (∀ x, SStep.index x ∉ P1) ∧ TagSteps σ projected ty P1 T u := by
  induction steps with
  | here =>
    intro _ T pre
    cases List.prefix_nil.mp pre
    exact ⟨[], _, by simp, .here _ _⟩
  | @field projected ty el t f g i rest s hf _ ih =>
    intro static T pre
    cases T with
    | nil => exact ⟨[], _, by simp, .here _ _⟩
    | cons e T =>
      obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.mp pre
      obtain ⟨P1, u, clean, more⟩ := ih (fun x h => static x (List.mem_cons_of_mem _ h)) T tail
      exact ⟨.field f :: P1, u, by simpa using clean, .field hf more⟩
  | @payload projected ty el t vn f vs n i rest s hv hf hn _ ih =>
    intro static T pre
    cases T with
    | nil => exact ⟨[], _, by simp, .here _ _⟩
    | cons e T =>
      obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.mp pre
      obtain ⟨P1, u, clean, more⟩ := ih (fun x h => static x (List.mem_cons_of_mem _ h)) T tail
      exact ⟨.payload vn f :: P1, u, by simpa using clean, .payload hv hf hn more⟩
  | index => exact fun static => absurd List.mem_cons_self (static _)

variable (laws : StateLaws σ) (old : σ.typed o ty = true) (new : σ.typed y ty = true)
  (declared : DeclaredAbove row d ty cs)
  (agrees : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → y.at? e.path.below = x.at? e.path.below)
  (differs : DiffersAt (namedAt σ cs false ty) (roomsAt σ cs false ty) o y)

include laws old new declared agrees differs

/-- Where a declared path above a listed place leads in the entering version,
the shortest one above every listed place is met. -/
private theorem declared_met : ∀ (n : Nat) (p : Path), p.length < n → ∀ {P : SPath} {t : Tagged} {u : σ.Ty},
    (∀ x, SStep.index x ∉ P) → TagSteps σ false ty P t u →
    (∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ Lands σ ty P e.path.below) →
    t <+: tagsTo (some o) p → ∃ q, q <+: p ∧ Met (namedAt σ cs false ty) o y x q
  | 0, _, lt, _, _, _, _, _, _, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, p, lt, P, t, u, static, steps, entry, ⟨rest, eq⟩ => by
    obtain ⟨q, pre, tags⟩ := tags_prefix eq.symm
    by_cases higher : ∃ r, r <+: q ∧ r ≠ q ∧ namedAt σ cs false ty (tagsTo (some o) r)
    · obtain ⟨r, le, ne, c, hc, s1, s2, split, names⟩ := higher
      obtain ⟨P', path, entry'⟩ := declared c hc
      obtain ⟨t1, t2, u', rfl, steps'⟩ := path.steps (.inl names)
      have short : r.length < q.length :=
        Nat.lt_of_le_of_ne le.length_le fun same => ne (le.eq_of_length same)
      have bound := pre.length_le
      obtain ⟨q', under, met⟩ := declared_met n r (by omega) path.static steps' entry'
        ⟨t2 ++ s2, by rw [split, List.append_assoc]⟩
      exact ⟨q', under.trans (le.trans pre), met⟩
    have clear : ∀ r, r <+: q → r ≠ q → ¬ namedAt σ cs false ty (tagsTo (some o) r) :=
      fun r le ne named => higher ⟨r, le, ne, named⟩
    have first := walk_of_tags (idx := fun _ => none) laws steps static o q old tags.symm
    have last := walk_of_tags (idx := fun _ => none) laws steps static y q new
      ((tags_same differs q clear).trans tags).symm
    obtain ⟨_, reach, _⟩ := StateProof.walk_reaches laws old first
    obtain ⟨_, _, b, found, _⟩ := StateProof.walk_reaches laws new last
    obtain ⟨e, mem, cat, param, lands⟩ := entry
    have atCut : q = e.path.below := by
      rw [← lands _ _ _ steps, ← tags, tagsTo_numbers]
    refine ⟨q, pre, reach, clear, b, found, ?_⟩
    rw [← found, atCut]
    exact (agrees e mem cat param).symm

/-- The overlay of the entering version with the store holds what the store does
at every path where the selected input does. Each listed place has a declared
path above it. -/
theorem declared_overlay (plain : cs.any ChangedPlace.everyValue = false) {cut : Path}
    (same : y.at? cut = x.at? cut) : (headerOverlay σ false o x ty cs).at? cut = x.at? cut := by
  obtain ⟨takes, room⟩ := overlay_takes laws plain false o x ty
  refine overlay_at (named_closed _ _ _) differs (overlay_differs false o x ty cs) takes room
    (headerOverlay_mix false o x ty cs) ?_ ?_ same
  · rintro r ⟨c, hc, s1, s2, split, names⟩
    obtain ⟨P, path, entry⟩ := declared c hc
    obtain ⟨t1, t2, u, rfl, steps⟩ := path.steps (.inl names)
    exact declared_met laws old new declared agrees differs (r.length + 1) r (Nat.lt_succ_self _)
      path.static steps entry ⟨t2 ++ s2, by rw [split, List.append_assoc]⟩
  · intro _ s here
    have listed : ∃ c ∈ cs, ∃ s1 s2, tagsTo (some o) cut ++ s = s1 ++ s2 ∧
        (FromEach σ (TagNames σ c) c false ty s1 ∨ FromEach σ (TagRooms σ c) c false ty s1) := by
      rcases here with ⟨c, hc, s1, s2, eq, names⟩ | ⟨c, hc, rooms⟩
      · exact ⟨c, hc, s1, s2, eq, .inl names⟩
      · exact ⟨c, hc, _, [], (List.append_nil _).symm, .inr rooms⟩
    obtain ⟨c, hc, s1, s2, split, names⟩ := listed
    obtain ⟨P, path, entry⟩ := declared c hc
    obtain ⟨t1, t2, u, rfl, steps⟩ := path.steps names
    have front : t1 <+: tagsTo (some o) cut ++ s := ⟨t2 ++ s2, by rw [split, List.append_assoc]⟩
    rcases List.prefix_or_prefix_of_prefix front (List.prefix_append _ s) with inside | beyond
    · exact .inr (declared_met laws old new declared agrees differs (cut.length + 1) cut (Nat.lt_succ_self _)
        path.static steps entry inside)
    · obtain ⟨P1, u1, static, first⟩ := steps_prefix steps path.static _ beyond
      have walk := walk_of_tags (idx := fun _ => none) laws first static o cut old rfl
      exact .inl (StateProof.walk_reaches laws old walk).2.1

end Declared

section Header

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v : SValuation}

/-- The type and the capture of a formal's entry are the same in the entering
state and in the input selected on an edge. -/
theorem entering_parts (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (wi : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (cover : CoversUnder σ input a v) {r ev : String} {d : FormalReads}
    (formal : entering.formal? r = some d) (root : entering.rootVer r = some ev) :
    ∃ ty c p, entering.tyOf ev = some ty ∧ entering.tyOf (entryVerName r) = some ty ∧
      contentIn (evalAll σ v entering) d.capture = some c ∧ input.formal? r = some d ∧
      input.tyOf (entryVerName r) = some ty ∧ contentIn (evalAll σ v input) d.capture = some c ∧
      captureTyped σ ty d.mode a.entry p c = true := by
  have hp := headerParts_of laws formed
  have shares : SharesRoots entering input := by
    rcases edge with eq | next
    · subst input
      exact ⟨wf, rfl, fun rv hm => ⟨rv.2, hm, rfl⟩, fun _ _ _ _ => rfl⟩
    exact ⟨wi, hp.known _ next, hp.roots _ next, fun b hb u hu => (hp.params b hb u hu).2.2 _ next⟩
  have nodes : ∀ n ∈ entering.nodes, n ∈ input.nodes := by
    rcases edge with eq | next
    · rw [eq]
      exact fun _ hm => hm
    exact backedge_nodes laws kept next
  obtain ⟨last, member, typeEq⟩ := shares.roots (r, ev) (mem_of_lookup _ root)
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, last) member
  unfold RootAgreement at agree
  dsimp only at agree
  have formal' := (JoinCovered.formal_same wf wi shares.known r).trans formal
  rw [formal'] at agree
  obtain ⟨c, ty, F⟩ := formalParts_of laws agree
  have hasCap := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
  have hasTy := has_of_isVer (wf_known wf (r, d) (known_of_formal formal)).1
  exact ⟨ty, c, p, typeEq.symm.trans F.verTy, (tyOf_cases wf wi nodes (.inl hasTy)).symm.trans F.entryTy,
    (content_cases v wf wi nodes (.inl hasCap)).symm.trans F.capture, formal', F.entryTy, F.capture, F.held⟩

/-- Both parts of a header's cuts, for the entering edge and a back edge, from a
declared path above each listed place. -/
theorem HeaderCuts.of_declared (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (wi : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (ValueAt σ row alive a.store))
    {before : Store} (start : AtFormals entering v (ValueAt σ row alive before))
    (stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      Tracked row alive r d → ReferentThere σ a.store ty c)
    (declared : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → ∀ ev ty s p c, entering.rootVer r = some ev →
        entering.tyOf ev = some ty → captureTyped σ ty d.mode s p c = true → PartsDeclared row d ty (h.placesOf r)) :
    HeaderCuts row alive entering input h nexts a v := by
  refine ⟨stored, ?_, ?_⟩
  · intro r d formal written part
    obtain ⟨ev, _, _, root, _⟩ := start r d formal
    obtain ⟨ty, c, p, type, _, _, _, _, _, held⟩ := entering_parts laws wf wi formed kept edge cover formal root
    obtain ⟨e, mem, write, param, _⟩ := (declared r d formal written part ev ty _ p c root type held).written
    exact ⟨e, mem, write, param⟩
  intro r d formal written part ev ty c o x root type cap old actual
  obtain ⟨t, saved, p, type', inputTy, cap', formal', entryTy, capture, held⟩ :=
    entering_parts laws wf wi formed kept edge cover formal root
  have tyEq : t = ty := Option.some.inj (type'.symm.trans type)
  have capEq : saved = c := Option.some.inj (cap'.symm.trans cap)
  rw [tyEq] at inputTy entryTy held
  rw [capEq] at capture held
  have entries := declared r d formal written part ev ty _ p c root type held
  obtain ⟨e, mem, write, param, bare⟩ := entries.written
  by_cases projected : d.mode.isSome = true
  · exact .inl ⟨projected, e, mem, write, param, bare projected⟩
  have mode := Bool.eq_false_iff.mpr projected
  have tracked : Tracked row alive r d := tracked_row mem write param
  obtain ⟨base, keys, rfl⟩ : ∃ base keys, c = .ref base keys := by
    have single := Writes.capture_mode held
    rw [mode] at single
    cases c with
    | ref => exact ⟨_, _, rfl⟩
    | range => cases single
    | owned => cases held
  -- The value the loop was entered with, and the one selected on this edge.
  obtain ⟨ev', t0, c0, root0, type0, cap0, entered⟩ := start r d formal
  cases Option.some.inj (root0.symm.trans root)
  cases Option.some.inj (type0.symm.trans inputTy)
  cases Option.some.inj (cap0.symm.trans cap)
  rw [old] at entered
  obtain ⟨now, t1, c1, root1, type1, cap1, value⟩ := incoming r d formal'
  cases Option.some.inj (type1.symm.trans entryTy)
  cases Option.some.inj (cap1.symm.trans capture)
  obtain ⟨y, finish⟩ := Option.isSome_iff_exists.mp (value.present tracked)
  rw [finish] at value
  have parts := (partial_list formed formal written (by
    intro b hb eq
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp part b.2
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq⟩, rfl⟩)))).1
  have change : DiffersAt (namedAt σ (h.placesOf r) d.mode.isSome ty)
      (roomsAt σ (h.placesOf r) d.mode.isSome ty) o y := by
    rcases edge with eq | next
    · subst input
      cases Option.some.inj (root1.symm.trans root)
      cases Option.some.inj (finish.symm.trans old)
      exact .same _
    · have made := backedge_differs laws wf wi formed kept next cover parts root root1 type old finish
      rwa [projection_mode formal] at made
  have above := entries.above mode
  refine .inr ⟨overlay_changes laws mode tracked entered value above change, ?_⟩
  intro next b hb cat same cut z path
  left
  have agrees : ∀ b ∈ row, b.cat = .writes → b.path.param = d.parameter →
      y.at? b.path.below = x.at? b.path.below := by
    intro b hb cat same
    have right := agrees_entry a.store b (.ref base keys) b.path.below (base.below b.path.below) ⟨rfl, rfl⟩
    rw [actual] at right
    exact (value.agrees b hb cat same b.path.below (base.below b.path.below) ⟨rfl, rfl⟩).trans right.symm
  have first := entered.base tracked
  have second := value.base tracked
  rw [mode] at first second change ⊢
  have plain := (backedge_listed kept next parts root root1).1
  exact declared_overlay laws (first o rfl) (second y rfl) above agrees change plain
    (by rw [path.1]; exact agrees b hb cat same)

end Header

end Kernel.ReferentVersions
