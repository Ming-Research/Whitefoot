module

public import Whitefoot.CallProof.PresentLocations
public import Whitefoot.StateProof.RowPlaces
public import Whitefoot.ViewsProof.Written

/-!
# A function's own write lies under an entry of its row

Chapter 9 has each path a node writes at a reference parameter begin with an entry
of the function's row [EFF-2]. The entry's path is then a beginning of the written
one (`written_entry`), so where the written path selects what is over a place, its
entry does too (`held_split`, `walk_over`, `held_last`). The state counts that entry as a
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

theorem fits_take {Fit : T → Owned → Prop} : ∀ {ts : List (StepR T)} {x : Sel} (k : Nat),
    FitsAlong tc val st Fit x ts → FitsAlong tc val st Fit x (ts.take k)
  | [], _, k, _ => by
    rw [List.take_nil]
    trivial
  | _ :: _, _, 0, _ => trivial
  | _ :: ts, _, k + 1, h => by
    refine ⟨h.1, fun tag y hy => ?_⟩
    cases cut : ts.take k with
    | nil => trivial
    | cons r rs =>
      rw [← cut]
      refine fits_take k (h.2 tag y ?_)
      rw [cut] at hy
      cases ts with
      | nil =>
        rw [List.take_nil] at cut
        cases cut
      | cons => exact hy

section Listed

variable {call more : Bool} {x y : Sel}

/-- The last step of a path selects as `StepNow` has it. -/
theorem at_last {r : StepR T} (h : StepNow tc val st false x r y) : y ∈ stepsAt tc val st call false x r := by
  cases r with
  | part t w =>
    show y ∈ (if (false && w.oneSlot) = true then
        (formationStep tc val st x (.part t (if call then w.duringCall else w))).toList.flatMap fun z =>
          z.places.map Sel.one
      else (formationStep tc val st x (.part t w)).toList)
    rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
    exact Option.mem_toList.2 (alone_part.1 h)
  | _ => exact Option.mem_toList.2 h

/-- A step that a path goes on below is over what it selects as the last, read as a call
reaches it where the walk is during one. -/
theorem last_step {r : StepR T} (h : y ∈ stepsAt tc val st call more x r) :
    ∃ z ∈ stepsAt tc val st call false x (bif call then r.duringCall else r), ∀ e ∈ y.places, e ∈ z.places := by
  cases r with
  | part b w =>
    have key : ∃ z, formationStep tc val st x (.part b (if call then w.duringCall else w)) = some z ∧
        ∀ e ∈ y.places, e ∈ z.places := by
      by_cases front : (StepR.part b w).ordered = true ∨ more = false
      · have formed := alone_part.1 (at_run front h)
        cases call with
        | false => exact ⟨y, formed, fun _ he => he⟩
        | true =>
          cases x with
          | one p =>
            obtain ⟨z, hz⟩ := part_formed formed w.duringCall
            refine ⟨z, hz, fun e he => ?_⟩
            obtain ⟨z', hz', he'⟩ := part_reached formed he
            rw [hz] at hz'
            cases hz'
            exact he'
          | elems q es =>
            have bad : (none : Option Sel) = some y := formed_sel formed
            cases bad
      · have one : w.oneSlot = true := by
          cases one : w.oneSlot with
          | true => rfl
          | false => exact absurd (Or.inl (show (!w.oneSlot) = true by simp [one])) front
        have on : more = true := by
          cases more with
          | true => rfl
          | false => exact absurd (Or.inr rfl) front
        subst on
        obtain ⟨z, hz, e, he, rfl⟩ := at_slot one h
        exact ⟨z, hz, fun e' he' => by rw [List.mem_singleton.1 he']; exact he⟩
    obtain ⟨z, hz, sub⟩ := key
    cases call with
    | false => exact ⟨z, at_last (alone_part.2 hz), sub⟩
    | true => exact ⟨z, at_last (r := .part b w.duringCall) (alone_part.2 hz), sub⟩
  | _ => cases call <;> exact ⟨y, h, fun _ he => he⟩

/-- What a beginning of a path selects lies among what the same steps select as a whole
path, read as a call reaches it where the walk is during one. -/
theorem held_last : ∀ {ts : List (StepR T)} {x : Sel}, SelectsAt tc val st call more x ts y →
    ∃ z, SelectsAt tc val st call false x (bif call then stepsDuringCall ts else ts) z ∧ ∀ e ∈ y.places, e ∈ z.places
  | [], x, h => by
    cases call <;> exact ⟨y, h, fun _ he => he⟩
  | [r], x, ⟨tag, q, hq, h⟩ => by
    have eq : y = q := h
    subst eq
    obtain ⟨z, hz, sub⟩ := last_step hq
    cases call with
    | false => exact ⟨z, ⟨tag, z, hz, rfl⟩, sub⟩
    | true =>
      refine ⟨z, ⟨?_, z, hz, rfl⟩, sub⟩
      cases r with
      | part => cases x <;> trivial
      | _ => exact tag
  | r :: t :: ts, x, ⟨tag, q, hq, h⟩ => by
    obtain ⟨z, rest, sub⟩ := held_last h
    have flag : (more || !(t :: ts).isEmpty) = true := Bool.or_true _
    rw [flag] at hq
    cases call with
    | false => exact ⟨z, ⟨tag, q, hq, rest⟩, sub⟩
    | true =>
      refine ⟨z, ⟨tag, q, ?_, rest⟩, sub⟩
      cases ts <;> exact hq

/-- What a walk selects lies within what it starts from. -/
theorem walk_over [DecidableEq T] : ∀ {ts : List (StepR T)} {x : Sel}, WalkNow tc val st more x ts y → .deref ∉ ts →
    MeasuresOne tc val st x ts → ∀ e ∈ y.places, ∃ c ∈ x.places, c.covers e = true
  | [], x, h, _, _, e, he => by
    have eq : y = x := h
    rw [eq] at he
    exact ⟨e, he, ov_covers_refl e⟩
  | r :: ts, x, ⟨q, hq, rest⟩, nd, one, e, he => by
    have next : MeasuresOne tc val st q ts := by
      intro i m hi z hz
      refine one (i + 1) m hi z ⟨q, ?_, hz⟩
      have flag : (more || !ts.isEmpty) = true := by
        cases ts with
        | nil => cases hi
        | cons => exact Bool.or_true _
      rw [flag] at hq
      exact hq
    obtain ⟨c, hc, cov⟩ := walk_over rest (fun hm => nd (List.mem_cons_of_mem _ hm)) next e he
    have first : ∃ c' ∈ x.places, c'.covers c = true := by
      cases x with
      | one p =>
        refine ⟨p, List.mem_singleton.2 rfl, walk_under (st := st) (val := val) (tc := tc) (ts := [r])
          (more := more || !ts.isEmpty) (fun hm => nd (by rw [List.mem_singleton.1 hm]; exact List.mem_cons_self))
          ⟨q, ?_, rfl⟩ c hc⟩
        rw [show ((more || !ts.isEmpty) || !([] : List (StepR T)).isEmpty) = (more || !ts.isEmpty) from Bool.or_false _]
        exact hq
      | elems b es =>
        have formed : ∀ {s : StepR T}, selStep tc val st (.elems b es) s = none →
            formationStep tc val st (.elems b es) s ≠ some q := by
          intro s none_ h
          rw [formed_sel h] at none_
          cases none_
        cases r with
        | deref => exact absurd List.mem_cons_self nd
        | measure m =>
          obtain ⟨_, bad⟩ := one 0 m rfl (.elems b es) rfl
          cases bad
        | index t i =>
          obtain ⟨c', hc', eq⟩ := Option.map_eq_some_iff.1 (show es[val i]?.map Sel.one = some q from
            formed_sel (show formationStep tc val st (.elems b es) (.index t i) = some q from hq))
          rw [← eq] at hc
          exact ⟨c', List.mem_of_getElem? hc', by rw [List.mem_singleton.1 hc]; exact ov_covers_refl c'⟩
        | range t lo hi =>
          have hq : (if b.keyed = true then none else some (Sel.elems b ((es.drop (val lo)).take (val hi - val lo)))) =
              some q := hq
          split at hq
          · cases hq
          · cases hq
            exact ⟨c, List.mem_of_mem_drop (List.mem_of_mem_take hc), ov_covers_refl c⟩
        | part t w =>
          have hq : if ((more || !ts.isEmpty) && w.oneSlot) = true then
              ∃ z, formationStep tc val st (.elems b es) (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, q = .one e
            else formationStep tc val st (.elems b es) (.part t w) = some q := hq
          split at hq
          · obtain ⟨z, hz, _⟩ := hq
            have bad : (none : Option Sel) = some z := formed_sel hz
            cases bad
          · exact absurd hq (formed rfl)
        | _ => exact absurd (show formationStep tc val st (.elems b es) _ = some q from hq) (formed rfl)
    obtain ⟨c', hc', cov'⟩ := first
    exact ⟨c', hc', ov_covers_trans cov' cov⟩

end Listed

/-! ## Renamed positions -/

theorem at_alike {call more : Bool} {x : Sel} {a b : StepR T} (shape : a.shape = b.shape)
    (vals : a.syms.map val = b.syms.map val) :
    stepsAt tc val st call more x a = stepsAt tc val st call more x b := by
  have form := CallProof.formation_alike (tc := tc) (st := st) (z := x) shape vals
  cases a with
  | range t lo hi =>
    cases b with
    | range t' lo' hi' =>
      simp only [StepR.shape, StepR.range.injEq, and_true] at shape
      simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
      show (x.rangeBelow tc st t (val lo) (val hi)).toList = (x.rangeBelow tc st t' (val lo') (val hi')).toList
      rw [shape, vals.1, vals.2]
    | _ => simp only [StepR.shape, reduceCtorEq] at shape
  | part t p =>
    cases b with
    | part t' p' =>
      simp only [StepR.shape, StepR.part.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      rfl
    | _ => simp only [StepR.shape, reduceCtorEq] at shape
  | _ =>
    cases b <;> first
      | exact congrArg Option.toList form
      | simp only [StepR.shape, reduceCtorEq] at shape

theorem shapes_cons {a b : StepR T} {ts us : List (StepR T)} (sh : SameShapes (a :: ts) (b :: us))
    (vs : SamePositions val val (a :: ts) (b :: us)) :
    (a.shape = b.shape ∧ a.syms.map val = b.syms.map val) ∧ SameShapes ts us ∧ SamePositions val val ts us ∧
      ts.isEmpty = us.isEmpty := by
  obtain ⟨ab, rest⟩ := List.cons.inj (show a.shape :: ts.map StepR.shape = b.shape :: us.map StepR.shape from sh)
  unfold SamePositions at vs
  rw [List.map_cons, List.map_cons] at vs
  obtain ⟨vals, later⟩ := List.cons.inj vs
  refine ⟨⟨ab, vals⟩, rest, later, ?_⟩
  cases ts with
  | nil => cases us with
    | nil => rfl
    | cons => cases rest
  | cons => cases us with
    | nil => cases rest
    | cons => rfl

theorem tag_alike {x : Sel} {a b : StepR T} (shape : a.shape = b.shape) (h : tagHeld st x a) : tagHeld st x b := by
  have eq : ∀ s : StepR T, tagHeld st x s.shape = tagHeld st x s := by
    intro s
    cases x <;> cases s <;> rfl
  rw [← eq b, ← shape, eq]
  exact h

/-- Renaming the captured positions keeps what a path selects in the store of the write. -/
theorem held_alike {call more : Bool} {y : Sel} : ∀ {ts us : List (StepR T)} {x : Sel}, SameShapes ts us →
    SamePositions val val ts us → SelectsAt tc val st call more x ts y → SelectsAt tc val st call more x us y
  | [], [], _, _, _, h => h
  | [], _ :: _, _, sh, _, _ => by cases sh
  | _ :: _, [], _, sh, _, _ => by cases sh
  | a :: ts, b :: us, x, sh, vs, ⟨tag, q, hq, h⟩ => by
    obtain ⟨⟨shape, vals⟩, rest, later, same⟩ := shapes_cons sh vs
    refine ⟨tag_alike shape tag, q, ?_, held_alike rest later h⟩
    rw [← same, ← at_alike shape vals]
    exact hq

theorem fits_alike {Fit : T → Owned → Prop} : ∀ {ts us : List (StepR T)} {x : Sel}, SameShapes ts us →
    SamePositions val val ts us → FitsAlong tc val st Fit x ts → FitsAlong tc val st Fit x us
  | [], [], _, _, _, h => h
  | [], _ :: _, _, sh, _, _ => by cases sh
  | _ :: _, [], _, sh, _, _ => by cases sh
  | a :: ts, b :: us, x, sh, vs, h => by
    obtain ⟨⟨shape, vals⟩, rest, later, same⟩ := shapes_cons sh vs
    have base : b.baseTy? = a.baseTy? := by
      have eq : ∀ s : StepR T, s.shape.baseTy? = s.baseTy? := by
        intro s
        cases s <;> rfl
      rw [← eq b, ← shape, eq]
    refine ⟨fun q t u hq ht => h.1 q t u hq (base.symm.trans ht), fun tag y hy => ?_⟩
    refine fits_alike rest later (h.2 (tag_alike shape.symm tag) y ?_)
    rw [same]
    refine mem_stepsAt.1 ?_
    rw [at_alike shape vals]
    exact mem_stepsAt.2 hy

variable [DecidableEq T]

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

/-- A write under what a path selects, from what the parameter holds, is attributed to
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
    {x X : Sel} (sel : h.sel? = some x) (walk : SelectsAt tc val a.store false false x ts X)
    (fits : FitsAlong tc val a.store (Shaped tc) x ts) (nd : .deref ∉ ts)
    (nm : ∀ m, StepR.measure m ∉ ts) {e z : Place} (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt a.store c).isSome = true) :
    attributedWrite S a root z true = true := by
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
  obtain ⟨Y, one, two⟩ := held_split (as := ts.take k) (bs := ts.drop k)
    (by rw [List.take_append_drop]; exact walk)
  obtain ⟨c', hc', cov⟩ := walk_over (held_during two).now (fun hm => nd (List.mem_of_mem_drop hm))
    (fun i m hi => absurd (List.mem_of_mem_drop (List.mem_of_getElem? hi)) (nm m)) e he
  obtain ⟨Z, whole_walk, sub⟩ := held_last one
  have parts : ∀ y ∈ observePath σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x))
      (row.region (frozenIndex S a.entry (a.inputs d) d)) [] ty (captureContents a.store h) (heldRange h),
      y.typed = true := by
    intro y hy
    rw [hmode] at hy
    exact typed y (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, region_mem mem _, rfl⟩, hy⟩)
  have direct : .deref ∉ us := CallProof.from_deref (CallProof.from_shapes sh false)
    (fun hm => nd (List.mem_of_mem_take hm))
  obtain ⟨ps, places, under⟩ := row_covers (call := false) goes direct (whole plain) (fun no => by cases no) hmode sel
    (fits_alike sh vals (fits_take k fits)) (held_alike sh vals whole_walk) (sub c' hc') (ov_covers_trans cov hc) above
    parts
  exact attributed_of hd capture (by rw [rootVer]; exact hty) mem plain places under

end OwnEntry
end StateProof
end Kernel
