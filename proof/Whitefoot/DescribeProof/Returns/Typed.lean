module

public import Whitefoot.DescribeProof.BodyKept
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.Returns.Arrival
public import Whitefoot.DescribeProof.Returns.Covering
public import Whitefoot.DescribeProof.Returns.TypedStore
public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.DescribeProof.Returns.WrittenArguments
public import Whitefoot.DescribeProof.Returns.Supplied
public import Whitefoot.StateProof.Follows

/-!
# The store a body call leaves holds values of its types

Each place a call writes lies under one an argument selects. That holds a value of
the parameter's referent type at the call and at the callee's end
(`written_passed`), and the caller's two stores hold there what the machine does
(`passed_part`). `CallLed` says steps of types lead to it from the root the
argument's target names, so the whole root holds a value of its type
(`store_typed`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites RootsMade OwnWriteApart

/-- Keep the sparse default as well as the aggregate tag and width. -/
theorem parent_shape {a b : Store} {z : Place} (same : SameParent a b z) : SameShape b a z := by
  unfold SameShape
  rcases same with ⟨_, _, _, _, ha, hb, size⟩ | ⟨_, _, ha, hb, numbers⟩
  · rw [ownedAt_get ha, ownedAt_get hb]
    simp only [Option.map_some, Held.shape, size]
  · rw [ownedAt_get ha, ownedAt_get hb]
    simp only [Option.map_some, Held.shape, numbers]

theorem changed_at_return {a b : Store} {ws : List (String × Place)}
    (outside : ∀ p, (∀ w ∈ ws, ¬ w.2.overlaps p) → b.get? p = a.get? p)
    (around : ∀ w ∈ ws, ancestorsKept ws a b w = true) : Changed (Listed ws) a b := by
  refine ⟨fun z off => outside z fun y hy => Bool.eq_false_iff.1 (off y.2 ⟨y.1, hy⟩), ?_⟩
  rintro p ⟨r, hp⟩ z above ne none_
  exact ancestors_agg (around (r, p) hp) above ne fun y hy => none_ y ⟨r, hy⟩

theorem quiet_shape {a b : Store} {ws : List (String × Place)} (changed : Changed (Listed ws) a b)
    (z : Place) (off : ∀ w ∈ ws, w.2.covers z = false) : SameShape a b z := by
  by_cases hit : ∃ w ∈ ws, z.covers w.2 = true
  · obtain ⟨w, hw, above⟩ := hit
    have ne : z ≠ w.2 := by
      intro eq
      have no := off w hw
      rw [eq, ov_covers_refl] at no
      cases no
    exact Eq.symm (parent_shape (changed.above w.2 ⟨w.1, hw⟩ z above ne fun q ⟨r, hq⟩ => off (r, q) hq))
  · unfold SameShape
    rw [changed.frame z]
    rintro q ⟨r, hq⟩
    exact Bool.eq_false_iff.2 fun overlap => hit ⟨(r, q), hq, by
      unfold Place.overlaps at overlap
      rw [show q.covers z = false from off (r, q) hq, Bool.false_or] at overlap
      exact overlap⟩

/-- Compare the candidate arrival directly to the ending machine. A vacancy
beside the selected place can change a common ancestor's contents, but cannot
change its shape. No comparison of the caller's other observations is used. -/
theorem selected_agreement {a b t : Store} {ps : List Place} {Z : Root → Prop} {D : Place → Prop}
    {ws : List (String × Place)} {p : Place} (changed : Changed (Listed ws) a b)
    (taken : ∀ w ∈ ws, b.get? w.2 = t.get? w.2)
    (edits : CallProof.KeptOutside Z D (a.emptied ps) t)
    (listed : ∀ d, D d → ∃ w ∈ ws, w.2.covers d = true)
    (root : Z p.root) (away : ∀ d ∈ ps, d.overlaps p = false) :
    b.get? p = t.get? p ∧ ∀ z : Place, z.covers p = true → p.covers z = false →
      (b.get? z).map Held.shape = (t.get? z).map Held.shape := by
  have agree (z : Place) (hz : Z z.root) (clear : ∀ d ∈ ps, d.covers z ≠ true) : SameShape b t z := by
    by_cases hit : ∃ w ∈ ws, w.2.covers z = true
    · obtain ⟨w, hw, over⟩ := hit
      obtain ⟨l, rfl⟩ := covers_split over
      exact congrArg (Option.map Held.shape) (StorePut.below_of (taken w hw) l)
    · have machine := WritesUnder.shape_after (q := z) (edits z.root hz) rfl fun d hd over => by
        obtain ⟨w, hw, covers⟩ := listed d hd
        exact hit ⟨w, hw, ov_covers_trans covers over⟩
      rw [shape_emptied, List.any_eq_false.mpr clear, ite_eq_right Bool.false_ne_true] at machine
      have same := quiet_shape changed z fun w hw => Bool.eq_false_iff.2 fun over => hit ⟨w, hw, over⟩
      exact Eq.trans (Eq.symm same) machine.symm
  constructor
  · apply PlaceFrame.lookup_of_shapes
    intro z below
    refine agree z ((ov_covers_iff.mp below).1.symm ▸ root) fun d hd over => ?_
    exact Bool.false_ne_true ((away d hd).symm.trans (meets over below))
  · intro z above _
    refine agree z ((ov_covers_iff.mp above).1 ▸ root) fun d hd over => ?_
    exact Bool.false_ne_true ((away d hd).symm.trans (meets (ov_covers_trans over above) (ov_covers_refl p)))

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- Each place a reference holds is of its type, where what it names is there. -/
theorem named_typed {σ : StateSetting} {s : Store} {ty : σ.Ty} {c : Held} (there : ReferentThere σ s ty c) :
    (∀ p ∈ heldPlaces c, ∃ el, (p, el) ∈ c.typedPlaces ty) ∧
      ∀ x ∈ c.typedPlaces ty, x.1 ∈ heldPlaces c ∧ ∃ a, s.get? x.1 = some (.owned a) ∧ σ.typed a x.2 = true := by
  obtain ⟨u, content, there⟩ := there
  cases c with
  | owned _ => exact False.elim there
  | ref z ks =>
    refine ⟨fun p hp => ⟨ty, ?_⟩, fun x hx => ?_⟩
    · rw [List.mem_singleton.1 hp]
      exact List.mem_singleton.2 rfl
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨List.mem_singleton.2 rfl, u, ownedAt_get content, typed_of_typedHeld there⟩
  | range b es ks =>
    obtain ⟨_, _, el, he, each⟩ := there
    refine ⟨fun p hp => ⟨el, List.mem_flatMap.2 ⟨el, ?_, List.mem_map.2 ⟨p, hp, rfl⟩⟩⟩, fun x hx => ?_⟩
    · rw [he]
      exact List.mem_singleton.2 rfl
    · obtain ⟨el', hel, mem⟩ := List.mem_flatMap.1 hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
      rw [Option.mem_toList, he] at hel
      obtain rfl := Option.some.inj hel
      obtain ⟨v, at_, typed⟩ := each p hp
      exact ⟨hp, v, ownedAt_get at_, typed_of_typedHeld typed⟩

/-- What a reference selects is there in a store that holds at its places what one does
in which it fits its type. -/
theorem fits_there (h : StaticPremises w permits src env start received) {s s' : Store}
    {rty : (R.setting src).Ty} {t : R.BodyTy} {v : Held} (own : R.ownType src rty = some t)
    (same : ∀ p ∈ heldPlaces v, s'.get? p = s.get? p) (fit : selFitsExcept (R.cells src) s [] t v.sel? = true)
    (whole : ∃ r : Root, rangeHeldOk (r, v) = true) (counted : v.counted) :
    ReferentThere (R.setting src) s' rty v := by
  rcases ClauseReads.named_there h own same fit whole counted with
    ⟨p, ks, u, rfl, at_, typed⟩ | ⟨b, es, ks, rfl, nodup, under, held, _⟩
  · exact ⟨u, at_, typedHeld_of_typed h.laws typed⟩
  · exact ⟨_, rfl, nodup, under, held⟩

variable {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt}
  {strand under : Strand SourcePt} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
  {passed : List (String × Held)} {dests : List Place} {q : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt}
  {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)} {D : Place → Prop}

/-- What an argument the callee's row writes through selects is a part of its type in the
caller's store before the call and after it. -/
theorem part_of_agreement (h : StaticPremises w permits src env start received)
    {v : Held} {rty : (R.setting src).Ty}
    (stores : ArgumentStoresAgree a1.store store events (.call entry passed dests resume))
    (agree : ∀ p ∈ heldPlaces v, a2.store.get? p = atEnd.store.get? p ∧
      ∀ z : Place, z.covers p = true → p.covers z = false →
        (a2.store.get? z).map Held.shape = (atEnd.store.get? z).map Held.shape)
    (fit : v.counted ∧ ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts ∧
      ∀ p ∈ ts, ∀ z : Place, z.covers p = true → p.covers z = false →
        (atEnd.store.get? z).map Held.shape = (store.get? z).map Held.shape)
    (roots : ∀ p ∈ heldPlaces v, ∀ d ∈ dests, store.get? d = none → d.overlaps p = false) :
    ReferentThere (R.setting src) a1.store rty v ∧ ∀ y ∈ v.typedPlaces rty, Part a1.store a2.store y := by
  obtain ⟨counted, t, ts, own, targets, fits, shapes⟩ := fit
  have places : heldPlaces v = ts := by
    cases v with
    | owned _ => cases targets
    | ref => cases targets; rfl
    | range => cases targets; rfl
  have first := fits_there h (s' := a1.store) own
    (fun p hp => stores.1 p fun d hd gone => roots p hp d hd gone) fits.atCall fits.whole counted
  have last := fits_there h (s' := a2.store) own (fun p hp => (agree p hp).1) fits.atEnd fits.whole counted
  refine ⟨first, fun y hy => ?_⟩
  obtain ⟨mem, a, here, _⟩ := (named_typed first).2 y hy
  obtain ⟨_, b, there, typed⟩ := (named_typed last).2 y hy
  refine ⟨⟨a, here⟩, ⟨b, there, typed⟩, fun z above strict => ?_⟩
  have out : ∀ d ∈ dests, store.get? d = none → d.covers z = false := by
    intro d hd gone
    refine Bool.eq_false_iff.2 fun over => ?_
    have meet := meets (ov_covers_trans over above) (ov_covers_refl y.1)
    rw [roots y.1 mem d hd gone] at meet
    cases meet
  have start_ : (a1.store.get? z).map Held.shape = (store.get? z).map Held.shape :=
    stores.2.2 z fun d hd gone => Bool.eq_false_iff.1 (out d hd gone)
  have run := shapes y.1 (places ▸ mem) z above strict
  exact start_.trans (run.symm.trans ((agree y.1 mem).2 z above strict).symm)

theorem part_of_fit (h : StaticPremises w permits src env start received)
    {v : Held} {rty : (R.setting src).Ty}
    (stores : ArgumentStoresAgree a1.store store events (.call entry passed dests resume))
    (kept : StrandLocal.SameOn (KeptRoot s under.holding k.act) atEnd.store
      (a2.store.emptied ((Control.call entry passed dests resume).vacated store)))
    (fit : v.counted ∧ ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) store atEnd.store dests t v ts ∧
      ∀ p ∈ ts, ∀ z : Place, z.covers p = true → p.covers z = false →
        (atEnd.store.get? z).map Held.shape = (store.get? z).map Held.shape)
    (roots : ∀ p ∈ heldPlaces v, KeptRoot s under.holding k.act p.root ∧
      ∀ d ∈ dests, store.get? d = none → d.overlaps p = false) :
    ReferentThere (R.setting src) a1.store rty v ∧ ∀ y ∈ v.typedPlaces rty, Part a1.store a2.store y := by
  have clear : ∀ d ∈ (Control.call entry passed dests resume).vacated store, d ∈ dests ∧ store.get? d = none := by
    intro d hd
    change d ∈ dests.filter (fun x => (store.get? x).isNone) at hd
    obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
    exact ⟨dest, Option.isNone_iff_eq_none.mp empty⟩
  refine part_of_agreement (a1 := a1) (a2 := a2) (atEnd := atEnd) h stores ?_ fit fun p hp => (roots p hp).2
  intro p hp
  refine ⟨place_of_emptied kept (roots p hp).1 fun d hd => (roots p hp).2 d (clear d hd).1 (clear d hd).2, ?_⟩
  intro z above _
  have out : ∀ d ∈ dests, store.get? d = none → d.covers z = false := by
    intro d hd gone
    refine Bool.eq_false_iff.2 fun over => ?_
    have meet := meets (ov_covers_trans over above) (ov_covers_refl p)
    rw [(roots p hp).2 d hd gone] at meet
    cases meet
  have root : KeptRoot s under.holding k.act z.root := (ov_covers_iff.mp above).1 ▸ (roots p hp).1
  have end_ : (a2.store.get? z).map Held.shape = (atEnd.store.get? z).map Held.shape := by
    have eq : ((a2.store.emptied ((Control.call entry passed dests resume).vacated store)).get? z).map Held.shape =
        (atEnd.store.get? z).map Held.shape := congrArg _ (kept.get? z.path root)
    have none_ : ((Control.call entry passed dests resume).vacated store).any (fun d => d.covers z) = false := by
      rw [List.any_eq_false]
      intro d hd
      rw [out d (clear d hd).1 (clear d hd).2]
      exact Bool.false_ne_true
    rw [shape_emptied, none_] at eq
    exact eq
  exact end_

/-- At a transfer the argument store is exact. Agreement on the
surviving root therefore also gives agreement at every ancestor. -/
theorem tail_part (h : StaticPremises w permits src env start received)
    {v : Held} {rty : (R.setting src).Ty} {Z : Root → Prop} {finish : Store}
    (stores : a1.store = store) (kept : ∀ p : Place, Z p.root → a2.store.get? p = finish.get? p)
    (fit : v.counted ∧ ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) store finish [] t v ts ∧
      ∀ p ∈ ts, ∀ z : Place, z.covers p = true → p.covers z = false →
        (finish.get? z).map Held.shape = (store.get? z).map Held.shape)
    (roots : ∀ p ∈ heldPlaces v, Z p.root) :
    ReferentThere (R.setting src) a1.store rty v ∧ ∀ y ∈ v.typedPlaces rty, Part a1.store a2.store y := by
  subst store
  obtain ⟨counted, t, ts, own, targets, fits, shapes⟩ := fit
  have places : heldPlaces v = ts := by
    cases v with
    | owned _ => cases targets
    | ref => cases targets; rfl
    | range => cases targets; rfl
  have first := fits_there h (s' := a1.store) own (fun _ _ => rfl) fits.atCall fits.whole counted
  have last := fits_there h (s' := a2.store) own
    (fun p hp => kept p (roots p hp)) fits.atEnd fits.whole counted
  refine ⟨first, fun y hy => ?_⟩
  obtain ⟨mem, a, here, _⟩ := (named_typed first).2 y hy
  obtain ⟨_, b, there, typed⟩ := (named_typed last).2 y hy
  refine ⟨⟨a, here⟩, ⟨b, there, typed⟩, fun z above strict => ?_⟩
  have root : Z z.root := (ov_covers_iff.mp above).1 ▸ roots y.1 mem
  have eq : a2.store.get? z = finish.get? z := kept z root
  exact (shapes y.1 (places ▸ mem) z above strict).symm.trans
    (congrArg (Option.map Held.shape) eq.symm)

/-- Only a proper subplace was replayed, and the resulting element
differs from both the argument and the physical return. -/
def MixedReplay (ws : List (String × Place)) (initial restored finish : Store) (p : Place) : Prop :=
  restored.get? p ≠ initial.get? p ∧ restored.get? p ≠ finish.get? p ∧
    (∀ w ∈ ws, w.2.covers p = false) ∧ ∃ w ∈ ws, p.covers w.2 = true

/-- An element kept intact or copied in full is already typed. Ancestor
shapes follow from the replay even if another argument writes a sibling. -/
theorem tail_part_replayed (h : StaticPremises w permits src env start received)
    {v : Held} {rty : (R.setting src).Ty} {finish : Store} {ws : List (String × Place)}
    (stores : a1.store = store) (taken : ReplayedWrites ws a1 a2 finish)
    (fit : v.counted ∧ ∃ t ts, R.ownType src rty = some t ∧ v.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) store finish [] t v ts ∧
      ∀ p ∈ ts, ∀ z : Place, z.covers p = true → p.covers z = false →
        (finish.get? z).map Held.shape = (store.get? z).map Held.shape)
    (mixed : ∀ p ∈ heldPlaces v, MixedReplay ws a1.store a2.store finish p → False) :
    ReferentThere (R.setting src) a1.store rty v ∧ ∀ y ∈ v.typedPlaces rty, Part a1.store a2.store y := by
  obtain ⟨first, parts⟩ := tail_part (a2 := { a2 with store := finish }) (Z := fun _ => True)
    h stores (fun _ _ => rfl) fit (fun _ _ => trivial)
  refine ⟨first, fun y hy => ?_⟩
  have last := parts y hy
  have copied (p : Place) (w : String × Place) (hw : w ∈ ws) (over : w.2.covers p = true) :
      a2.store.get? p = finish.get? p := by
    obtain ⟨l, rfl⟩ := covers_split over
    exact StorePut.below_of (taken.taken w hw) l
  refine ⟨last.before, ?_, ?_⟩
  · obtain ⟨mem, a, here, typed⟩ := (named_typed first).2 y hy
    by_cases old : a2.store.get? y.1 = a1.store.get? y.1
    · exact ⟨a, old.trans here, typed⟩
    by_cases full : a2.store.get? y.1 = finish.get? y.1
    · rw [full]
      exact last.after
    have off : ∀ w ∈ ws, w.2.covers y.1 = false :=
      fun w hw => Bool.eq_false_iff.mpr fun hit => full (copied _ w hw hit)
    refine (mixed _ mem ⟨old, full, off, ?_⟩).elim
    apply Classical.byContradiction
    intro none
    apply old
    apply taken.outside
    intro w hw hit
    unfold Place.overlaps at hit
    rcases Bool.or_eq_true_iff.mp hit with over | under
    · exact Bool.false_ne_true ((off w hw).symm.trans over)
    · exact none ⟨w, hw, under⟩
  · intro z above strict
    by_cases hit : ∃ w ∈ ws, w.2.covers z = true
    · obtain ⟨w, hw, over⟩ := hit
      unfold SameShape
      rw [copied z w hw over]
      exact last.above z above strict
    exact quiet_shape (changed_at_return taken.outside taken.around) z
      fun w hw => Bool.eq_false_iff.mpr fun over => hit ⟨w, hw, over⟩

/-- The supplied case uses the same caller restoration as the source case. -/
theorem Supplied.passed_part (h : StaticPremises w permits src env start received)
    {b : BodyReturn R src m prior} {run : Supplied.Run b env start received}
    {x : String} {v : Held} {ty : (R.setting src).Ty} (c : Supplied.Capture run x v ty)
    {region : RowRegion} (writes : (x, region) ∈ (R.setting src).rowWrites b.info.callee)
    (restored : b.Restores D a2)
    (roots : ∀ p ∈ heldPlaces v, KeptRoot b.s b.under.holding b.k.act p.root) :
    ReferentThere (R.setting src) b.a1.store ty v ∧ ∀ y ∈ v.typedPlaces ty, Part b.a1.store a2.store y := by
  have fit := (c.fit h).2
  exact part_of_fit (under := b.under) (k := b.k) (s := b.s) (a1 := b.a1) (a2 := a2) h
    b.given.2.2.2.2.1 (restored.kept b.under b.running) (Supplied.written_passed h c writes)
    fun p hp => ⟨roots p hp, fun d hd gone => fit.taken d hd gone p hp⟩

theorem passed_part (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (stores : ArgumentStoresAgree a1.store store events (.call entry passed dests resume))
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    {ws : List (String × Place)} (changed : Changed (Listed ws) a1.store a2.store)
    (taken : ∀ z ∈ ws, a2.store.get? z.2 = atEnd.store.get? z.2)
    (edits : CallProof.KeptOutside (KeptRoot s under.holding k.act) D
      (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store)
    (listed : ∀ d, D d → ∃ z ∈ ws, z.2.covers d = true)
    {x : String} {region : RowRegion} (writes : (x, region) ∈ (R.setting src).rowWrites info.callee)
    {ty rty : (R.setting src).Ty} (param : (x, ty) ∈ info.ctx.params) (referent : (R.setting src).referent ty = some rty)
    {v : Held} (given : (x, v) ∈ passed)
    (roots : ∀ p ∈ heldPlaces v, KeptRoot s under.holding k.act p.root ∧
      ∀ d ∈ dests, store.get? d = none → d.overlaps p = false) :
    ReferentThere (R.setting src) a1.store rty v ∧ ∀ y ∈ v.typedPlaces rty, Part a1.store a2.store y := by
  obtain ⟨counted, t, ts, own, targets, fits, _, shapes⟩ :=
    written_passed h (acceptedCodeFormed R src h.accepts h.reads) free so.execution
      row into state ends writes param referent given
  refine part_of_agreement (atEnd := atEnd) (a1 := a1) (a2 := a2) h.static stores ?_
    ⟨counted, t, ts, own, targets, fits, shapes⟩ fun p hp => (roots p hp).2
  intro p hp
  refine selected_agreement changed taken edits listed (roots p hp).1 fun d hd => ?_
  change d ∈ dests.filter (fun x => (store.get? x).isNone) at hd
  obtain ⟨dest, empty⟩ := List.mem_filter.mp hd
  exact (roots p hp).2 d dest (Option.isNone_iff_eq_none.mp empty)

/-- The acts that evaluate a call's arguments are formed in the state they start from. -/
theorem arguments_formed (h : DescribePremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : stateAt (R.symbolic src) (R.derives src) (SPt.of g.point) = some st) : st.actsFormed before = true := by
  have mem := HeaderCounters.into_mem into fun e => by cases e
  have here := (acceptedCodeFormed R src h.accepts h.reads).2 q (RootsLive.listed_order h.accepts h.reads mem)
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into, Bool.and_eq_true] at here
  have formed := here.2
  simp only [Into.formedIn, state, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
  exact formed.1.1

/-- Lift the typed parts to the caller's whole store. Only the arguments' own arrival is needed for the formal regions. -/
theorem typed_at_arguments (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received made earlier)
    (frames : FramesAgree) (reach : ParametersReachStorage) (ready : Ready made s g)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (well : (st.applyAll before).WellFormed = true)
    {v : SValuation} (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {finish : Store}
    (taken : ReplayedWrites (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 finish)
    (separate : let ws := callPlaces (R.setting src) (st.applyAll before) info v a1.store
      ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (apart : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      PhysicalApart (st.applyAll before) a2 z.1 z.2)
    (lookups : lookupsKept (st.applyAll before) a1 a2
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true)
    (source : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∃ c rty, (∃ p ∈ heldPlaces c, p.covers z.2 = true) ∧ ReferentThere (R.setting src) a1.store rty c ∧
        (∀ y ∈ c.typedPlaces rty, Part a1.store a2.store y) ∧
        (∀ y ∈ c.typedPlaces rty, ∃ u ∈ rootPlaces (st.applyAll before) a1 z.1, ∃ q, y.1 = u.1.below q ∧
          TypeLeads (R.setting src) (tagsAt a1.store u.1) u.2 q y.2) ∧
        ∀ d c ty, (st.applyAll before).formal? z.1 = some d → a1.capture d = some c →
          ((st.applyAll before).rootVer z.1).bind (st.applyAll before).tyOf = some ty →
          ReferentThere (R.setting src) a1.store ty c) :
    StoreTyped (R.setting src) (st.applyAll before) a2 := by
  letI := R.bodyTypes src
  have laws := h.laws
  have formed := (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).1
  have rooted := CallWriteApart.formed_roots formed
  have once : OneEach (st.applyAll before) := by
    have state : stateAt (R.symbolic src) (R.derives src) (SPt.of g.point) = some st := at_.state
    have wf := Formed.accepted_wellFormed R src h.accepts h.reads laws _ _ state
    exact acts_once laws (StateProof.Extend.wellFormed_iff.1 wf) (arguments_formed h at_.into state)
      (states_once h.accepts h.reads laws _ _ at_.state)
  obtain ⟨_, on, _, _, _, _, _, _, _, _, K⟩ := CallWriteApart.facts_at_arguments h frames reach covered acceptedCodeFormed free so ready at_
  have changed := changed_at_return taken.outside taken.around
  refine store_typed laws cov well once rooted taken.same changed (quiet_shape changed) separate lookups
    apart (fun z hz => ?_) fun z hz d c ty hd cap hty => ?_
  · obtain ⟨c, rty, ⟨p, hp, over⟩, there, parts, leads, _⟩ := source z hz
    obtain ⟨el, mem⟩ := (named_typed there).1 p hp
    exact ⟨(p, el), over, parts _ mem, leads _ mem⟩
  · obtain ⟨_, _, _, _, _, _, captured⟩ := source z hz
    refine ⟨captured d c ty hd cap hty, ?_⟩
    obtain ⟨ver, hold, tyVer⟩ := Option.bind_eq_some_iff.1 hty
    obtain ⟨_, _, _, _, _, ty2, G, _, _⟩ := formal_at K on cov rooted (mem_of_lookup _ hold) hd (t := a1.store) fun _ _ => rfl
    obtain rfl := Option.some.inj (tyVer.symm.trans ty2)
    obtain ⟨numbers, positioned⟩ := K.reach.evaluated _ _ a1 args on _ d hd
    exact WholeTyped.region_selecting G.listed.selects numbers positioned

/-- Lift the typed parts to the caller's whole store at the return of a physical call. -/
theorem typed_at_call (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {ctl : Control SourcePt} {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (well : (st.applyAll before).WellFormed = true)
    {v : SValuation} (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (taken : TakenAfter R src (m :: prior) s made earlier g store events ctl
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 params atEnd)
    (separate : let ws := callPlaces (R.setting src) (st.applyAll before) info v a1.store
      ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (apart : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      PhysicalApart (st.applyAll before) a2 z.1 z.2)
    (lookups : lookupsKept (st.applyAll before) a1 a2
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true)
    (source : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∃ c rty, (∃ p ∈ heldPlaces c, p.covers z.2 = true) ∧ ReferentThere (R.setting src) a1.store rty c ∧
        (∀ y ∈ c.typedPlaces rty, Part a1.store a2.store y) ∧
        (∀ y ∈ c.typedPlaces rty, ∃ u ∈ rootPlaces (st.applyAll before) a1 z.1, ∃ q, y.1 = u.1.below q ∧
          TypeLeads (R.setting src) (tagsAt a1.store u.1) u.2 q y.2) ∧
        ∀ d c ty, (st.applyAll before).formal? z.1 = some d → a1.capture d = some c →
          ((st.applyAll before).rootVer z.1).bind (st.applyAll before).tyOf = some ty →
          ReferentThere (R.setting src) a1.store ty c) :
    StoreTyped (R.setting src) (st.applyAll before) a2 :=
  typed_at_arguments h covered free (soFar_before so row.before) frames reach row.ready at_ well cov
    taken.toReplayedWrites separate apart lookups source

/-- Type the replay from the argument prefix and the surviving typed
parts of the written parameters. No resumption is needed here. -/
theorem replay_typed {finish : Store} (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received made earlier)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallLed R src env start made earlier)
    (ready : Ready made s g)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args)
    (partsAt : ∀ x region, (x, region) ∈ (R.setting src).rowWrites info.callee →
      ∀ ty rty, (x, ty) ∈ info.ctx.params → (R.setting src).referent ty = some rty →
      ∀ c, (x, c) ∈ passed → ReferentThere (R.setting src) a1.store rty c ∧
        ∀ y ∈ c.typedPlaces rty, Part a1.store a2.store y)
    (well : (st.applyAll before).WellFormed = true)
    {v : SValuation} (hv : args v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (taken : ReplayedWrites (callPlaces (R.setting src) (st.applyAll before) info v a1.store)
      a1 a2 finish)
    (values : ReturnArgs (R.setting src) (st.applyAll before) info v (parameters (g.origin, (made.counts g.origin).acts) info passed))
    (one : ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon, ∃ t,
      chosenTargets (st.applyAll before) v x = [t])
    (separate : let ws := callPlaces (R.setting src) (st.applyAll before) info v a1.store
      ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (apart : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      PhysicalApart (st.applyAll before) a2 z.1 z.2)
    (lookups : lookupsKept (st.applyAll before) a1 a2
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true) :
    StoreTyped (R.setting src) (st.applyAll before) a2 := by
  letI := R.bodyTypes src
  have formed := (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).1
  -- What the call writes lies under a place an argument selects.
  have source : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∃ c rty, (∃ p ∈ heldPlaces c, p.covers z.2 = true) ∧ ReferentThere (R.setting src) a1.store rty c ∧
        (∀ y ∈ c.typedPlaces rty, Part a1.store a2.store y) ∧
        (∀ y ∈ c.typedPlaces rty, ∃ u ∈ rootPlaces (st.applyAll before) a1 z.1, ∃ q, y.1 = u.1.below q ∧
          TypeLeads (R.setting src) (tagsAt a1.store u.1) u.2 q y.2) ∧
        ∀ d c ty, (st.applyAll before).formal? z.1 = some d → a1.capture d = some c →
          ((st.applyAll before).rootVer z.1).bind (st.applyAll before).tyOf = some ty →
          ReferentThere (R.setting src) a1.store ty c := by
    rintro ⟨r, z⟩ hz
    obtain ⟨x, hx, t, chosen, rfl, among⟩ := mem_callPlaces.mp hz
    obtain ⟨t', only⟩ := one x hx
    obtain rfl : t = t' := by
      rw [only] at chosen
      exact List.mem_singleton.1 chosen
    obtain ⟨⟨name, region⟩, writes, _, e, he, eqn, ref, rty, looked, eq, refers, tp, held⟩ := write_argument formed values hx
    have eqn : e.name = name := eqn
    subst eqn
    have canon := Growing.canon_of_has well (has_of_tyOf tp)
    have mem := (at_entry (info := info) (passed := passed) (g.origin, (made.counts g.origin).acts)).2 e he
    have param : (e.name, e.ty) ∈ info.ctx.params := by
      rw [← values.1]
      exact List.mem_map.2 ⟨e, he, rfl⟩
    obtain ⟨there, parts⟩ := partsAt _ _ writes _ _ param refers _ mem
    have held' : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon ref) = some e.held := by
      rw [← eq]
      exact held
    have tp' : (st.applyAll before).tyOf ((st.applyAll before).canon ref) = some e.ty := by
      rw [← eq]
      exact tp
    obtain ⟨live, _, _⟩ := gives.references v hv cov e.name ref e.held e.ty rty looked held' tp' refers
    have selected : ((st.applyAll before).targetsOf (st.applyAll before).nodes.length ref).filter
        (RefTarget.selected v (evalAll (R.setting src) v (st.applyAll before))) = [t] := by
      have only := only
      unfold chosenTargets at only
      rw [eq, CallReads.targetsOf_canon (by rw [eq] at canon; exact canon)] at only
      exact only
    obtain ⟨leads, captured⟩ := led s g ready q before info after st inputs a1 args at_ v hv cov e.name region ref
      writes looked live t selected e.held rty held' (by rw [tp', Option.bind_some]; exact refers)
    refine ⟨e.held, rty, ?_, there, parts, leads, captured⟩
    cases hp : rowPlaces (R.setting src) (st.applyAll before) v a1.store x.1 t x.2 with
    | none => rw [hp] at among; cases among
    | some ps =>
      rw [hp] at among
      obtain ⟨c, _, _, _, _, hc, _, _, _, _, places, _⟩ := rowPlaces_spec hp
      replace hc : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon x.1) = some c := hc
      rw [canon, held] at hc
      obtain rfl := Option.some.inj hc
      unfold RowRegion.places at places
      dsimp only at places
      obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp places
      obtain ⟨_, _, physical⟩ := Extend.mapM_mem _ mapped z among
      exact FollowsProof.physical_held physical
  exact typed_at_arguments h covered free so frames reach ready at_ well cov taken separate apart lookups source

/-- Any candidate for this body return holds typed observations. Only the
physical comparison is required, so typing can complete the place check. -/
theorem taken_typed (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallLed R src env start made earlier)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (stores : ArgumentStoresAgree a1.store store events (.call entry passed dests resume))
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store entry passed a1 args)
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (roots : ∀ x v, (x, v) ∈ passed → ∀ p ∈ heldPlaces v, KeptRoot s under.holding k.act p.root ∧
      ∀ d ∈ dests, store.get? d = none → d.overlaps p = false)
    (well : (st.applyAll before).WellFormed = true)
    {v : SValuation} (hv : args v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (taken : TakenAfter R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 params atEnd)
    (edits : CallProof.KeptOutside (KeptRoot s under.holding k.act) D
      (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store)
    (listed : ListedAt D (st.applyAll before) info a1 v)
    (values : ReturnArgs (R.setting src) (st.applyAll before) info v (parameters (g.origin, (made.counts g.origin).acts) info passed))
    (one : ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon, ∃ t,
      chosenTargets (st.applyAll before) v x = [t])
    (separate : let ws := callPlaces (R.setting src) (st.applyAll before) info v a1.store
      ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (apart : ∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      PhysicalApart (st.applyAll before) a2 z.1 z.2)
    (lookups : lookupsKept (st.applyAll before) a1 a2
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true) :
    StoreTyped (R.setting src) (st.applyAll before) a2 := by
  refine replay_typed h covered free (soFar_before so row.before) frames reach led row.ready at_ gives
    ?_ well hv cov taken.toReplayedWrites values one separate apart lookups
  intro x region writes ty rty param refers c mem
  exact passed_part (under := under) (a1 := a1) (a2 := a2) h free so row at_.into at_.state stores ends
    (changed_at_return taken.outside taken.around) taken.taken edits listed writes param refers mem (roots x c mem)

end Kernel.DescribeProof.Returns
