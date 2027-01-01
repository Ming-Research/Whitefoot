module

public import Whitefoot.StateProof.RowPlaces
public import Whitefoot.ViewsProof.Written

/-!
# A function's own write lies under an entry of its row

Chapter 9 has each path a node writes at a reference parameter begin with an entry
of the function's row [EFF-2]. The entry's path is then a beginning of the written
one (`written_entry`), so where the written path stands over a place, its entry
stands over it too (`stands_take`, `stands_over`). The state counts that entry as a
row of the parameter (`ParameterListed.counted`), and its places cover the write
(`RowPlaces.row_covers`). So the write is attributed to the row
(`written_attributed`), in the store at the write and of no comparison made when the
call began.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace OwnEntry

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath RowPlaces

variable {σ : StateSetting} {T K : Type} {tc : TypeCells T} {val : Valuation} {st : Store}

/-! ## A beginning of a path -/

theorem variants_take : ∀ {ts : List (StepR T)} {x : Sel} (k : Nat), VariantsHeld tc val st x ts →
    VariantsHeld tc val st x (ts.take k)
  | [], _, k, _ => by
    rw [List.take_nil]
    trivial
  | _ :: _, _, 0, _ => trivial
  | _ :: _, _, k + 1, h => ⟨h.1, fun y hy => variants_take k (h.2 y hy)⟩

theorem fits_take {Fit : T → Owned → Prop} : ∀ {ts : List (StepR T)} {x : Sel} (k : Nat),
    FitsAlong tc val st Fit x ts → FitsAlong tc val st Fit x (ts.take k)
  | [], _, k, _ => by
    rw [List.take_nil]
    trivial
  | _ :: _, _, 0, _ => trivial
  | _ :: _, _, k + 1, h => ⟨h.1, fun v y hy => fits_take k (h.2 v y hy)⟩

variable [DecidableEq T]

theorem stands_cons {x y z : Sel} {r : StepR T} {ts : List (StepR T)}
    (first : x.stepBound tc val st r = true ∧ x.stepShaped tc val st r = true)
    (hy : selStep tc val st x r = some y) (next : StandsFrom tc val st y ts z) : StandsFrom tc val st x (r :: ts) z := by
  refine ⟨?_, ?_⟩
  · unfold stepsHeld
    rw [first.1, first.2, hy]
    exact next.1
  · rw [walk_cons, hy]
    exact next.2

/-- A path that stands does so at each step before its end, and goes on from there. -/
theorem stands_take : ∀ {ts : List (StepR T)} {x z : Sel} (k : Nat), StandsFrom tc val st x ts z →
    ∃ y, StandsFrom tc val st x (ts.take k) y ∧ StandsFrom tc val st y (ts.drop k) z
  | [], x, z, k, h => by
    rw [List.take_nil, List.drop_nil]
    exact ⟨x, ⟨rfl, rfl⟩, h⟩
  | _ :: _, x, _, 0, h => ⟨x, ⟨rfl, rfl⟩, h⟩
  | _ :: _, _, _, k + 1, h => by
    obtain ⟨y, hy, next⟩ := stands_step h
    obtain ⟨w, one, two⟩ := stands_take k next
    exact ⟨w, stands_cons (stands_first h) hy one, two⟩

/-- One step to storage selects within what it is taken from. -/
theorem step_over {x y : Sel} {r : StepR T} (hy : selStep tc val st x r = some y) (nd : r ≠ .deref)
    (nm : ∀ m, r ≠ .measure m) : ∀ e ∈ y.places, ∃ c ∈ x.places, c.covers e = true := by
  intro e he
  cases x with
  | one q =>
    have at_ : ovStep tc val st (some (.one q)) r = some y := hy
    have under : Joins.Under (some (.one q)) e := by
      apply Joins.under_step (tc := tc) (v := val) (st := st) nd
      rw [at_]
      exact .of_mem he (ov_covers_refl _)
    obtain ⟨a, ha, cov⟩ := under
    rw [ov_cell_one.1 ha] at cov
    exact ⟨q, List.mem_singleton.2 rfl, cov⟩
  | elems b es =>
    cases r with
    | deref => exact absurd rfl nd
    | measure m => exact absurd rfl (nm m)
    | index t i =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (show es[val i]?.map Sel.one = some y from hy)
      exact ⟨c, List.mem_of_getElem? hc, by rw [List.mem_singleton.1 he]; exact ov_covers_refl c⟩
    | range t lo hi =>
      have hy' : (if b.keyed then none else some (Sel.elems (b.advance (val lo)) ((es.drop (val lo)).take (val hi - val lo)))) =
          some y := hy
      split at hy'
      · cases hy'
      · cases hy'
        exact ⟨e, List.mem_of_mem_drop (List.mem_of_mem_take he), ov_covers_refl e⟩
    | _ => cases (show (none : Option Sel) = some y from hy)

/-- What a path of storage selects lies within what it starts from. -/
theorem stands_over : ∀ {ts : List (StepR T)} {x z : Sel}, StandsFrom tc val st x ts z → .deref ∉ ts →
    (∀ m, StepR.measure m ∉ ts) → ∀ e ∈ z.places, ∃ c ∈ x.places, c.covers e = true
  | [], _, _, h, _, _, e, he => by
    cases stands_end h
    exact ⟨e, he, ov_covers_refl e⟩
  | r :: ts, _, _, h, nd, nm, e, he => by
    obtain ⟨y, hy, next⟩ := stands_step h
    obtain ⟨c, hc, cov⟩ := stands_over next (fun hm => nd (List.mem_cons_of_mem _ hm))
      (fun m hm => nm m (List.mem_cons_of_mem _ hm)) e he
    obtain ⟨c', hc', cov'⟩ := step_over hy (fun eq => nd (by rw [eq]; exact List.mem_cons_self))
      (fun m eq => nm m (by rw [eq]; exact List.mem_cons_self)) c hc
    exact ⟨c', hc', ov_covers_trans cov' cov⟩

/-- Renaming the captured positions preserves the formation and selection
of the prefix in the store of the write. -/
theorem projected_stands {ts us : List (StepR T)} {x y : Sel}
    (sh : SameShapes ts us) (vs : SamePositions val val ts us) (nd : .deref ∉ ts)
    (h : StandsFrom tc val st x ts y) : StandsFrom tc val st x us y := by
  have raw := ViewsProof.stepsFrom_of_held h.1 h.2
  have named := CallProof.steps_alike (u := st) (CallProof.from_shapes sh false) vs
    (fun no => by cases no) nd ⟨fun _ _ => rfl, fun _ _ => rfl⟩ raw
  exact ⟨CallProof.held_steps named, CallProof.fold_steps named⟩

omit [DecidableEq T] in
theorem projected_fits {ts us : List (StepR T)} {x : Sel} {Fit : T → Owned → Prop}
    (sh : SameShapes ts us) (vs : SamePositions val val ts us)
    (tags : VariantsHeld tc val st x ts) (fits : FitsAlong tc val st Fit x ts) :
    VariantsHeld tc val st x us ∧ FitsAlong tc val st Fit x us := by
  induction ts generalizing us x with
  | nil =>
    cases us with
    | nil => exact ⟨tags, fits⟩
    | cons => cases sh
  | cons a ts ih =>
    cases us with
    | nil => cases sh
    | cons b us =>
      obtain ⟨ab, rest⟩ := List.cons.inj (show a.shape :: ts.map StepR.shape = b.shape :: us.map StepR.shape from sh)
      unfold SamePositions at vs
      rw [List.map_cons, List.map_cons] at vs
      obtain ⟨vals, later⟩ := List.cons.inj vs
      have tag : tagHeld st x b := by
        have eq : ∀ s : StepR T, tagHeld st x s.shape = tagHeld st x s := by
          intro s; cases x <;> cases s <;> rfl
        rw [← eq b, ← ab, eq]
        exact tags.1
      have base : b.baseTy? = a.baseTy? := by
        have eq : ∀ s : StepR T, s.shape.baseTy? = s.baseTy? := by intro s; cases s <;> rfl
        rw [← eq b, ← ab, eq]
      have next (y : Sel) (hy : selStep tc val st x b = some y) :
          VariantsHeld tc val st y us ∧ FitsAlong tc val st Fit y us := by
        have raw := (CallProof.sel_alike (tc := tc) (st := st) (z := x) ab vals).trans hy
        exact ih (us := us) rest later (tags.2 y raw) (fits.2 tags.1 y raw)
      exact ⟨⟨tag, fun y hy => (next y hy).1⟩,
        fun q t u h ht => fits.1 q t u h (base.symm.trans ht), fun _ y hy => (next y hy).2⟩

variable [TypeSys T] [ContractReads K]

/-! ## The entry -/

/-- EFF-2: the path a node contributes to write at a reference parameter begins with
an entry the callers compare as a write. -/
theorem written_entry {prog : Prog T K} {self : Boundary T K} {v : BodyView T} (eff2 : eff2Check prog self v = none)
    {n : Nat} (bound : n < v.nodes.length) {y : PathAccess} (hy : y ∈ nodeContributes prog v n)
    (write : y.write = true) {x : String} (root : y.path.root = .refParam x) {o : OverlapAt T}
    (steps : o.stepwise y.path = true) {l : Loc T} (res : o.resolve y.path = some l) :
    ∀ val : Valuation, (∀ k ≤ (anchorSteps y.path.steps).length,
      ProjectedCut o val (y.path.upTo k) ((v.rowAccess n y).path.upTo k)) →
    ∃ c k us, (true, c) ∈ comparedCovers self ∧ o.resolve c = some (.path ⟨.refParam x, us⟩) ∧
      SameShapes (l.known.steps.take k) us ∧ SamePositions val val (l.known.steps.take k) us := by
  intro val projection
  obtain ⟨e, member, same, cuts⟩ := ViewsProof.exhibited_cut (self := self) bound hy root
  obtain ⟨w, hw, cat, len, path⟩ := ViewsProof.entry_states eff2 member
  obtain ⟨anchored, cut⟩ := cuts w.steps.length len
  have aligned := projection _ anchored
  have named : (v.rowAccess n y).path.upTo w.steps.length = ⟨.refParam w.root, w.steps⟩ := cut.symm.trans path
  rw [named] at aligned
  have raw : o.resolve (y.path.upTo w.steps.length) =
      some (.path ⟨.refParam x, l.known.steps.take w.steps.length⟩) := by
    have same : l.known.root = .refParam x := by
      have eq : l.known.root = l.root := by cases l <;> rfl
      exact eq.trans ((ViewsProof.stepwise_at steps res).1.trans root)
    rw [← same]
    exact (ViewsProof.stepwise_at steps res).2.2 _ anchored
  have member' : (true, (⟨.refParam w.root, w.steps⟩ : CodePath)) ∈ comparedCovers self := by
    unfold comparedCovers
    refine List.mem_append_left _ (List.mem_map.2 ⟨w, hw, ?_⟩)
    show (w.cat == .writes, (⟨.refParam w.root, w.steps⟩ : CodePath)) = _
    rw [cat (same.trans write)]
    rfl
  rcases aligned with eq | ⟨r, ts, us, before, after, sh, vs⟩
  · exact ⟨_, w.steps.length, _, member', eq.symm.trans raw, rfl, rfl⟩
  · have eq := Option.some.inj (before.symm.trans raw)
    obtain ⟨rfl, rfl⟩ := RPlace.mk.inj (Loc.path.inj eq)
    exact ⟨_, w.steps.length, us, member', after, sh, vs⟩

theorem region_mem {d : FormalReads} {row : RowRegion} (mem : row ∈ d.writes) (eval : Term → Option Int) :
    row.region eval ∈ d.regions σ eval false := by
  unfold FormalReads.regions
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨row, ?_, rfl⟩))
  exact List.mem_append_right _ mem

/-- A place under a path that stands from what the parameter holds lies under a place of
the row that is counted for the compared written entry the path begins with. The row
goes the whole way of that entry. -/
theorem written_row {self : Boundary T K} {o : OverlapAt T} {S : State σ} {a : ArrivalAt σ} {root ver : String}
    {d : FormalReads} {ty : σ.Ty} {t : T} {h : Held} (listed : ParameterListed σ tc self o d ty t)
    (read : CoversRead self o (positionTerms σ d) (frozenIndex S a.entry (a.inputs d) d) val)
    {c : CodePath} {ts : List (StepR T)} {k : Nat} (entry : (true, c) ∈ comparedCovers self)
    {us : List (StepR T)} (res : o.resolve c = some (.path ⟨.refParam d.parameter, us⟩))
    (sh : SameShapes (ts.take k) us) (vals : SamePositions val val (ts.take k) us)
    (hmode : heldRange h = d.mode.isSome)
    (typed : ∀ y ∈ observed S d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true)
    {x X : Sel} (sel : h.sel? = some x) (stands : StandsFrom tc val a.store x ts X)
    (vs : VariantsHeld tc val a.store x ts) (fits : FitsAlong tc val a.store (Shaped tc) x ts) (nd : .deref ∉ ts)
    (nm : ∀ m, StepR.measure m ∉ ts) {e z : Place} (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt a.store c).isSome = true) :
    ∃ row ∈ d.writes, row.measured = false ∧
      Goes σ tc d (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) val ty t
        (row.region (frozenIndex S a.entry (a.inputs d) d)) us ∧
      Whole val (row.region (frozenIndex S a.entry (a.inputs d) d)) us ∧
      ∃ ps, row.places σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty h
        (captureContents a.store h) = some ps ∧ ∃ q ∈ ps, q.covers z = true := by
  obtain ⟨row, mem, goes, whole, measured⟩ := listed.counted _ val read c _ entry res
  have plain : row.measured = false := by
    cases hm : row.measured with
    | false => rfl
    | true =>
      obtain ⟨m, hm⟩ := measured hm
      have mapped : StepR.measure m ∈ (ts.take k).map StepR.shape := by
        rw [show (ts.take k).map StepR.shape = us.map StepR.shape from sh]
        exact List.mem_map.mpr ⟨_, hm, rfl⟩
      obtain ⟨s, hs, eq⟩ := List.mem_map.mp mapped
      have same : s = .measure m := by cases s <;> first | exact eq | cases eq
      rw [same] at hs
      exact absurd (List.mem_of_mem_take hs) (nm m)
  obtain ⟨Y, one, two⟩ := stands_take k stands
  obtain ⟨c', hc', cov⟩ := stands_over two (fun hm => nd (List.mem_of_mem_drop hm))
    (fun m hm => nm m (List.mem_of_mem_drop hm)) e he
  have parts : ∀ y ∈ observePath σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x))
      (row.region (frozenIndex S a.entry (a.inputs d) d)) [] ty (captureContents a.store h) (heldRange h),
      y.typed = true := by
    intro y hy
    rw [hmode] at hy
    exact typed y (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, region_mem mem _, rfl⟩, hy⟩)
  have named := projected_stands sh vals (fun h => nd (List.mem_of_mem_take h)) one
  obtain ⟨tags, shaped⟩ := projected_fits sh vals (variants_take k vs) (fits_take k fits)
  obtain ⟨ps, places, under⟩ := row_covers goes (whole plain) hmode sel shaped (.inl named)
    tags hc' (ov_covers_trans cov hc) above parts
  exact ⟨row, mem, plain, goes, whole plain, ps, places, under⟩

/-- A write under a path that stands from what the parameter holds is attributed to
the function's row, where the path begins with a compared written entry. -/
theorem written_attributed {self : Boundary T K} {o : OverlapAt T} {S : State σ} {a : ArrivalAt σ} {root ver : String}
    {d : FormalReads} {ty : σ.Ty} {t : T} {h : Held} (listed : ParameterListed σ tc self o d ty t)
    (read : CoversRead self o (positionTerms σ d) (frozenIndex S a.entry (a.inputs d) d) val)
    {c : CodePath} {ts : List (StepR T)} {k : Nat} (entry : (true, c) ∈ comparedCovers self)
    {us : List (StepR T)} (res : o.resolve c = some (.path ⟨.refParam d.parameter, us⟩))
    (sh : SameShapes (ts.take k) us) (vals : SamePositions val val (ts.take k) us) (hd : S.formal? root = some d)
    (capture : a.capture d = some h) (rootVer : S.rootVer root = some ver) (hty : S.tyOf ver = some ty)
    (hmode : heldRange h = d.mode.isSome)
    (typed : ∀ y ∈ observed S d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true)
    {x X : Sel} (sel : h.sel? = some x) (stands : StandsFrom tc val a.store x ts X)
    (vs : VariantsHeld tc val a.store x ts) (fits : FitsAlong tc val a.store (Shaped tc) x ts) (nd : .deref ∉ ts)
    (nm : ∀ m, StepR.measure m ∉ ts) {e z : Place} (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt a.store c).isSome = true) :
    attributedWrite S a root z true = true := by
  obtain ⟨row, mem, plain, _, _, ps, places, under⟩ :=
    written_row listed read entry res sh vals hmode typed sel stands vs fits nd nm he hc above
  exact attributed_of hd capture (by rw [rootVer]; exact hty) mem plain places under

end OwnEntry
end StateProof
end Kernel
