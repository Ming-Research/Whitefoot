import Whitefoot.OwnProofs.RowPrefixWindows

/-!
# Reading a captured length beside a write [REF-2, EFF-5]

A projection on a range has no address to compare with the write. The
elements themselves still need their enclosing storage. Compare the actual
range before projection, keeping the judgment on the full substituted path. A
caller's own entry may take the length of a map's entries; its comparison then
keeps the write from reaching above them (`clearOfLength`).

The same holds of a descriptor word a path reads on its way: the judgment
speaks of the whole path, which may select nothing yet (`before_slot`).
-/

namespace Kernel.RowComparison

open Joins

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {pr : Query Ty → Bool}
  {val : Valuation} {entry now : Store} {act : ActId} {c : Ctx Ty} {G : TargetMap}
  {s t extra : List (StepR Ty)} {p q : RPlace Ty} {l r : Loc Ty} {x y : Sel}

private def ReachesDepth (s t : List (StepR Ty)) : Prop :=
  ∀ k m n, suffixDepth k s = some m → suffixDepth k t = some n → n ≤ m

omit [DecidableEq Ty] in
private theorem ReachesDepth.cons (a : StepR Ty) (le : ReachesDepth s t) :
    ReachesDepth (a :: s) (a :: t) := by
  intro k m n hm hn
  cases k with
  | false =>
    have hd : a ≠ .deref := by rintro rfl; cases hm
    have eq (ts : List (StepR Ty)) : suffixDepth false (a :: ts) =
        (suffixDepth a.selectsElems ts).map ((if a.isSlot then 2 else 1) + ·) := by
      cases a <;> first | rfl | contradiction
    rw [eq] at hm hn
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hn
    have bound := le _ _ _ hi hj
    omega
  | true =>
    cases a <;> simp only [suffixDepth] at hm hn <;> first | contradiction | exact le _ _ _ hm hn

/-- Either the pair already separates, or the comparison has passed all
steps of the shorter right path at equal depth. -/
private theorem depth_or_apart {same : Bool}
    (h : judgeSteps tc pr p s (t ++ extra) same = .disjoint) :
    judgeSteps tc pr p s t same = .disjoint ∨ ReachesDepth s t := by
  induction s generalizing p t same with
  | nil =>
    cases t with
    | nil => exact .inr (by intro k m n hm hn; simp [suffixDepth] at hm hn; omega)
    | cons => simp [judgeSteps] at h
  | cons a s ih =>
    cases t with
    | nil => exact .inr (by intro k m n _ hn; simp [suffixDepth] at hn; omega)
    | cons b t =>
      cases hj : stepJudge tc pr p a b <;>
        simp only [List.cons_append, judgeSteps, hj] at h ⊢
      · exact (ih h).imp_right fun le => by rw [← ov_identical hj]; exact le.cons _
      · refine (ih h).imp_right fun le => ?_
        obtain ⟨u, i, j, pairs, _, _⟩ := ov_transparent hj
        rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro k m n hm hn
          apply le.cons (.index u i) k m n hm
          cases k <;> exact hn
        · intro k m n hm hn
          apply le.cons (.segment u i) k m n hm
          cases k <;> exact hn
      · exact .inl trivial
      · contradiction

/-- `depth_or_apart` of the longer path compared first. -/
private theorem depth_or_apart_left {same : Bool}
    (h : judgeSteps tc pr p (t ++ extra) s same = .disjoint) :
    judgeSteps tc pr p t s same = .disjoint ∨ ReachesDepth s t := by
  induction s generalizing p t same with
  | nil =>
    cases t with
    | nil => exact .inr (by intro k m n hm hn; simp [suffixDepth] at hm hn; omega)
    | cons => simp [judgeSteps] at h
  | cons a s ih =>
    cases t with
    | nil => exact .inr (by intro k m n _ hn; simp [suffixDepth] at hn; omega)
    | cons b t =>
      cases hj : stepJudge tc pr p b a <;>
        simp only [List.cons_append, judgeSteps, hj] at h ⊢
      · exact (ih h).imp_right fun le => by rw [← ov_identical hj]; exact le.cons _
      · refine (ih h).imp_right fun le => ?_
        obtain ⟨u, i, j, pairs, _, _⟩ := ov_transparent hj
        rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro k m n hm hn
          apply le.cons (.index u j) k m n hm
          cases k <;> exact hn
        · intro k m n hm hn
          apply le.cons (.segment u j) k m n hm
          cases k <;> exact hn
      · exact .inl trivial
      · contradiction

/-- Whether steps from a selection of elements (`k`), or from one place, end
at a selection of elements. -/
private def endsElems : Bool → List (StepR Ty) → Bool
  | k, [] => k
  | _, a :: t => endsElems a.selectsElems t

private theorem walk_kind {z b : Sel} (hd : .deref ∉ t)
    (hb : t.foldl (ovStep tc val now) (some z) = some b) :
    b.base?.isSome = endsElems z.base?.isSome t := by
  induction t generalizing z with
  | nil => cases hb; rfl
  | cons a t ih =>
    rw [List.foldl_cons] at hb
    cases step : ovStep tc val now (some z) a with
    | none => rw [step, ov_none] at hb; cases hb
    | some y =>
      rw [step] at hb
      have kind := ih (fun h => hd (List.mem_cons_of_mem _ h)) hb
      rw [ov_step_kind (fun e => hd (by simp [e])) step] at kind
      exact kind

/-- The first path ends deeper than the second wherever the second ends at one
place. -/
private def PassesDepth (s t : List (StepR Ty)) : Prop :=
  ∀ k m n, suffixDepth k s = some m → suffixDepth k t = some n → endsElems k t = false → n < m

omit [DecidableEq Ty] in
private theorem PassesDepth.cons (a : StepR Ty) (lt : PassesDepth s t) :
    PassesDepth (a :: s) (a :: t) := by
  intro k m n hm hn one
  cases k with
  | false =>
    have hd : a ≠ .deref := by rintro rfl; cases hm
    have eq (ts : List (StepR Ty)) : suffixDepth false (a :: ts) =
        (suffixDepth a.selectsElems ts).map ((if a.isSlot then 2 else 1) + ·) := by
      cases a <;> first | rfl | contradiction
    rw [eq] at hm hn
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hn
    have bound := lt _ _ _ hi hj one
    omega
  | true =>
    cases a <;> simp only [suffixDepth] at hm hn <;> first | contradiction | exact lt _ _ _ hm hn one

/-- Either the pair already separates, or the left path has a step left after
all steps of the shorter right path at equal depth. -/
private theorem deeper_or_apart {same : Bool}
    (h : judgeSteps tc pr p s (t ++ extra) same = .disjoint) :
    judgeSteps tc pr p s t same = .disjoint ∨ PassesDepth s t := by
  induction s generalizing p t same with
  | nil =>
    cases t with
    | nil => cases extra <;> cases same <;> simp [judgeSteps] at h
    | cons => simp [judgeSteps] at h
  | cons a s ih =>
    cases t with
    | nil =>
      refine .inr fun k m n hm hn one => ?_
      have flat : k = false := one
      subst flat
      cases hn
      have hd : a ≠ .deref := by rintro rfl; cases hm
      have eq : suffixDepth false (a :: s) =
          (suffixDepth a.selectsElems s).map ((if a.isSlot then 2 else 1) + ·) := by
        cases a <;> first | rfl | contradiction
      rw [eq] at hm
      obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      show 0 < (if a.isSlot then 2 else 1) + i
      split <;> omega
    | cons b t =>
      cases hj : stepJudge tc pr p a b <;>
        simp only [List.cons_append, judgeSteps, hj] at h ⊢
      · exact (ih h).imp_right fun lt => by rw [← ov_identical hj]; exact lt.cons _
      · refine (ih h).imp_right fun lt => ?_
        obtain ⟨u, i, j, pairs, _, _⟩ := ov_transparent hj
        rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro k m n hm hn one
          refine lt.cons (.index u i) k m n hm ?_ one
          cases k <;> exact hn
        · intro k m n hm hn one
          refine lt.cons (.segment u i) k m n hm ?_ one
          cases k <;> exact hn
      · exact .inl trivial
      · contradiction

/-- A walk that selects at or above a place of no frozen value ends in none. -/
private theorem walk_outside {start a : Sel} {u w : Place} (wf : rangesWellFormed now = true)
    (hs : SibsO (some start)) (ha : s.foldl (ovStep tc val now) (some start) = some a)
    (hu : ovCell (some a) u) (cover : u.covers w = true) (nf : w.root.isFrozen = false) : a.inFrozen = false := by
  have after := ov_sibs_fold (tc := tc) (val := val) wf s hs
  rw [ha] at after
  rw [← ov_cell_frozen after hu, ← (ov_covers_iff.mp cover).1]
  exact nf

/-- The two walks start together. The left may be the anchor covering the
actual write. The right may have captured only a prefix of a page. -/
private theorem walks {start a b : Sel} {w z : Place}
    (wf : rangesWellFormed now = true) (hs : SibsO (some start))
    (hd : .deref ∉ s) (hd' : .deref ∉ t)
    (ha : s.foldl (ovStep tc val now) (some start) = some a)
    (hb : t.foldl (ovStep tc val now) (some start) = some b)
    (le : ReachesDepth s t) (hw : Under (some a) w) (hz : z ∈ b.places)
    (nfw : w.root.isFrozen = false) (nfz : z.root.isFrozen = false) :
    machineRel.properPrefix w z = false := by
  obtain ⟨u, hu, cover⟩ := hw
  obtain ⟨sa, m, hm, da⟩ := ov_suffixDepth wf hs hd ha (walk_outside wf hs ha hu cover nfw)
  obtain ⟨sb, n, hn, db⟩ := ov_suffixDepth wf hs hd' hb (walk_outside wf hs hb (.inl hz) (ov_covers_refl z) nfz)
  have len := (ov_covers_iff.mp cover).2.length_le
  have du := ov_cell_depth sa hu
  have dz := ov_place_depth sb hz
  have bound := le _ _ _ hm hn
  have ge : z.path.length ≤ w.path.length := by omega
  simp [machineRel, Nat.not_lt.mpr ge]

/-- As `walks`, where the left path goes on after the right one. -/
private theorem walksDeeper {start a b : Sel} {w z : Place}
    (wf : rangesWellFormed now = true) (hs : SibsO (some start))
    (hd : .deref ∉ s) (hd' : .deref ∉ t)
    (ha : s.foldl (ovStep tc val now) (some start) = some a)
    (hb : t.foldl (ovStep tc val now) (some start) = some b)
    (lt : PassesDepth s t) (one : b.base?.isSome = false) (hw : Under (some a) w) (hz : z ∈ b.places)
    (nfw : w.root.isFrozen = false) (nfz : z.root.isFrozen = false) :
    w.covers z = false := by
  obtain ⟨u, hu, cover⟩ := hw
  obtain ⟨sa, m, hm, da⟩ := ov_suffixDepth wf hs hd ha (walk_outside wf hs ha hu cover nfw)
  obtain ⟨sb, n, hn, db⟩ := ov_suffixDepth wf hs hd' hb (walk_outside wf hs hb (.inl hz) (ov_covers_refl z) nfz)
  have len := (ov_covers_iff.mp cover).2.length_le
  have du := ov_cell_depth sa hu
  have dz := ov_place_depth sb hz
  have bound := lt _ _ _ hm hn ((walk_kind hd' hb).symm.trans one)
  exact ov_no_cover (by omega)

omit [DecidableEq Ty] in
private theorem take_extra (s t : List (StepR Ty)) (n : Nat) (ge : s.length ≤ n) :
    ∃ tail, tail <+: t ∧ (s ++ t).take n = s ++ tail := by
  let cut := (s ++ t).take n
  have first : cut.take s.length = s := by
    rw [show cut = (s ++ t).take n from rfl, List.take_take, Nat.min_eq_left ge,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have eq : cut = s ++ cut.drop s.length := by
    simpa only [first] using (List.take_append_drop s.length cut).symm
  refine ⟨cut.drop s.length, ?_, eq⟩
  have whole : s ++ cut.drop s.length <+: s ++ t := by
    rw [← eq]
    exact List.take_prefix _ _
  exact (List.prefix_append_right_inj s).mp whole

/-- The steps of a row path select no elements but those they start from. -/
private theorem rowReach_elems {ss : List RowStep} {o : Option Sel} {b : RunBase} {es : List Place}
    (h : rowReach ss o = some (.elems b es)) : ss = [] := by
  cases ss with
  | nil => rfl
  | cons a rest =>
    exfalso
    have none_ (ts : List RowStep) : rowReach ts none = none := by
      induction ts with
      | nil => rfl
      | cons _ _ ih => exact ih
    change rowReach rest (rowReadStep o a) = some (.elems b es) at h
    have one : rowReadStep o a = none ∨ ∃ q, rowReadStep o a = some (.one q) := by
      cases o with
      | none => exact .inl rfl
      | some x =>
        cases x with
        | one q => exact .inr ⟨_, rfl⟩
        | elems c xs =>
          cases a with
          | field | payload => exact .inl rfl
          | measure m =>
            simp only [rowReadStep]
            split
            · exact .inr ⟨_, rfl⟩
            · exact .inl rfl
    rcases one with eq | ⟨q, eq⟩
    · rw [eq, none_] at h
      cases h
    · rw [eq, rowReach_one] at h
      cases h

/-- A covering entry longer than the path to selected elements takes their
length: a row step selects nothing else from elements, and one that selected
nothing could not have selected in the entry store. -/
private theorem shorter {b : RunBase} {es : List Place} {name : String} {write : Bool}
    {e : RowEntry} {v : Sel}
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (hy : Selected tc val now act G (.path q) (.elems b es))
    (cover : entryCovers tc pr name write (q.extend extra) e = true)
    (selects : concretize tc val entry act e.path.place = some v) :
    entryCovers tc pr name write q e = true ∨
      (True ∧ LengthEntry entry act (e.path.place (Ty := Ty)) (Sel.elems b es).places) := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq] at cover ⊢
  let n := (e.path.place (Ty := Ty)).steps.length
  by_cases le : n ≤ q.steps.length
  · refine .inl ⟨⟨cover.1.1, le⟩, ?_⟩
    have cut : (q.extend extra).take n = q.take n := by
      simp only [RPlace.take, RPlace.extend, List.take_append_of_le_length le]
    have shorter := cover.2
    rw [cut] at shorter
    exact shorter
  refine .inr ⟨trivial, ?_⟩
  obtain ⟨tail, _, eq⟩ := take_extra q.steps extra n (by omega)
  have same := ov_judge_same (beq_iff_eq.mp cover.2)
  have steps : (e.path.place (Ty := Ty)).steps = q.steps ++ tail :=
    (congrArg RPlace.steps same).trans eq
  have root : (e.path.place (Ty := Ty)).root = q.root :=
    (congrArg RPlace.root same).trans rfl
  have first : q.steps = (e.path.steps.take q.steps.length).map RowStep.toStepR := by
    have cut := congrArg (List.take q.steps.length) steps
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at cut
    rw [List.map_take]
    exact cut.symm
  obtain ⟨walk, hw, captured⟩ := hy.exactPath
  have cap := Sel.matchesCapture_prefix (x := .elems b es) captured
  cases walk with
  | one => cases cap
  | elems base full =>
    rw [ov_conc_fold, first, fold_rowSteps] at hw
    have none_ := rowReach_elems hw
    rw [none_] at hw first
    have start : rootSel entry act (e.path.place (Ty := Ty)).root = some (.elems base full) := by
      rw [show (e.path.place (Ty := Ty)).root = .refParam e.path.param from rfl, ← roots]
      rw [← root] at hw
      exact hw
    rw [first, List.map_nil, List.nil_append] at steps
    cases path : e.path.steps with
    | nil =>
      have zero : n = 0 := by
        show (e.path.steps.map RowStep.toStepR).length = 0
        rw [path]
        rfl
      omega
    | cons a rest =>
      have shape : (e.path.place (Ty := Ty)).steps = RowStep.toStepR a :: rest.map RowStep.toStepR := by
        show e.path.steps.map RowStep.toStepR = _
        rw [path]
        rfl
      cases a with
      | measure m => exact ⟨base, full, m, _, start, shape, fun z hz => cap.places_subset hz⟩
      | field | payload =>
        exfalso
        rw [ov_conc_fold, start, shape] at selects
        change (rest.map RowStep.toStepR).foldl (ovStep tc val entry) none = some v at selects
        rw [ov_none] at selects
        cases selects

def Ground (c : Ctx Ty) (val : Valuation) (entry : Store) (act : ActId) : Prop :=
  ∀ p q, c.proves (.apart p q) = true →
    apartGround c.tc c.proves c.body val entry act p q = true

/-- A reading of two walks from one start: where the left path has passed the
right one, a place at or under the left selection is related by `R` to each
place of the right, which selects elements where `kind` says so, both in no
frozen value. -/
private def Passed (tc : TypeCells Ty) (val : Valuation) (now : Store) (R : Place → Place → Prop)
    (kind : Bool) (s t : List (StepR Ty)) : Prop :=
  ∀ start a b w z, SibsO (some start) → .deref ∉ s → .deref ∉ t →
    s.foldl (ovStep tc val now) (some start) = some a →
    t.foldl (ovStep tc val now) (some start) = some b →
    b.base?.isSome = kind → Under (some a) w → z ∈ b.places →
    w.root.isFrozen = false → z.root.isFrozen = false → R w z

private theorem prefix_kind {x y : Sel} (h : x.IsPrefix y) : y.base?.isSome = x.base?.isSome := by
  cases x <;> cases y <;> simp_all [Sel.IsPrefix, Sel.base?]

/-- What the comparison of a cut right path needs of the relation `R`: apart
places have it, and so have two walks one of which passed the other. Where an
entry may take the length of the elements the right path selects (`L`), so has
a place that is above none of them. A place in a frozen value has it with every
other. -/
private structure Cuts (c : Ctx Ty) (val : Valuation) (now : Store) (R : Place → Place → Prop)
    (kind : Bool) (L : Prop) : Prop where
  apart : ∀ w z, w.clashes z = false → R w z
  outside : ∀ w z, (w.root.isFrozen = false → z.root.isFrozen = false → R w z) → R w z
  deep : ∀ p s t extra same, judgeSteps c.tc c.proves p s (t ++ extra) same = .disjoint →
    judgeSteps c.tc c.proves p s t same = .disjoint ∨ Passed c.tc val now R kind s t
  clear : L → ∀ w z, machineRel.properPrefix w z = false → R w z

/-- Every row entry over the longer path that selects at entry is over the
shorter one or, where `L` allows it, takes the length of the elements `y`. -/
private def CoversCut (c : Ctx Ty) (val : Valuation) (entry : Store) (act : ActId) (q : RPlace Ty)
    (extra : List (StepR Ty)) (L : Prop) (y : Sel) : Prop :=
  ∀ name write e v, entryCovers c.tc c.proves name write (q.extend extra) e = true →
    concretize c.tc val entry act e.path.place = some v →
    entryCovers c.tc c.proves name write q e = true ∨
      (L ∧ LengthEntry entry act (e.path.place (Ty := Ty)) y.places)

private theorem comparedPath {R : Place → Place → Prop} {L : Prop} (cuts : Cuts c val now R y.base?.isSome L)
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Cut c.tc val now act p x) (hy : Selected c.tc val now act G (.path q) y)
    (short : CoversCut c val entry act q extra L y)
    (hj : judge c.tc c.proves p (q.extend extra) = .disjoint)
    (w : Place) (hw : w ∈ x.places) (z : Place) (hz : z ∈ y.places) : R w z := by
  refine cuts.outside w z fun nfw nfz => ?_
  by_cases eq : p.root = q.root
  · have sep : judgeSteps c.tc c.proves ⟨p.root, []⟩ p.steps (q.steps ++ extra) true = .disjoint := by
      simpa only [judge, RPlace.extend, ← eq, beq_self_eq_true, ↓reduceIte] using hj
    rcases cuts.deep _ _ _ _ _ sep with near | passed
    · exact cuts.apart _ _ ((f.disjoint hx hy.cut (by
        simpa only [judge, Loc.known, ← eq, beq_self_eq_true, ↓reduceIte] using near)).1 w hw z hz)
    obtain ⟨start, b, base, walk, cap⟩ := hy.origin
    obtain ⟨nd, enc, _⟩ := hx.facts
    obtain ⟨a, ha⟩ := present enc
    rw [ha] at enc
    rw [ov_conc_fold, eq, base] at ha
    have sibs := (ov_root_sibs (act := act) f.ranges q.root).1
    rw [base] at sibs
    exact passed start a b w z sibs (fun h => nd _ h rfl) hy.noDeref ha walk (prefix_kind cap)
      (enc.outside.1 w hw nfw) (cap.places_subset hz) nfw nfz
  have sep : rootsApartFor p (q.extend extra) = true ∨ c.proves (.apart p (q.extend extra)) = true := by
    simp only [judge, show (q.extend extra).root = q.root from rfl, beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true, ↓reduceIte] at hj
    split at hj
    · exact .inl ‹_›
    split at hj
    · exact .inr ‹_›
    · contradiction
  rcases sep with apart | answer
  · have hr : rootsApart p.root q.root = true := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp apart).1).1
    have nd : .deref ∉ p.steps := fun h => hx.facts.1 _ h rfl
    have near : judge c.tc c.proves p q = .disjoint := by
      simp [judge, eq, rootsApartFor, hr, RPlace.hasDeref, nd, hy.noDeref]
    exact cuts.apart _ _ ((f.disjoint hx hy.cut near).1 w hw z hz)
  rcases (groundedLength (c := c) (q := q) (L := L) opened (ground _ _ answer) short
      (hx.comparedAt roots) (hy.cut.comparedAt roots)).2 with
    ⟨_, _, _, _, _, _, hu, hv, _, hab⟩ | ⟨_, apart⟩ | ⟨given, _, _, u, hu, clear⟩
  · exact cuts.apart _ _ ((beside_under (query_apart hab hu.2.1 hv.2.1)
      (covering_encloses hu) (covering_encloses hv)).1 w hw z hz)
  · exact cuts.apart _ _ ((rootsBeside_beside apart (hx.comparedAt roots) (hy.cut.comparedAt roots)).1 w hw z hz)
  · -- The caller's entry takes the length of these elements, and its written
    -- entry reaches above none of them.
    refine cuts.clear given w z ?_
    obtain ⟨a, ha, above⟩ := ((covering_encloses hu).1 w hw nfw).reach
    have miss := clear a ha z hz
    obtain ⟨root, le⟩ := ov_covers_iff.mp above
    cases e : machineRel.properPrefix w z with
    | false => rfl
    | true =>
      simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.isPrefixOf_iff_prefix] at e
      have yes : machineRel.properPrefix a z = true := by
        simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.isPrefixOf_iff_prefix]
        exact ⟨⟨root.symm.trans e.1.1, Nat.lt_of_le_of_lt le.length_le e.1.2⟩, ov_prefix_trans le e.2⟩
      exact yes.symm.trans miss

/-- Compare a selected place with the selection of a path the judgment read
further than it was walked. The caller tested every resolution of the extended
paths. Only the coherent pair is used for the two walks. -/
private theorem comparedCut {R : Place → Place → Prop} {L : Prop} (cuts : Cuts c val now R y.base?.isSome L)
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r y)
    (dx : l.suffixResolved) (dy : r.suffixResolved)
    (short : ∀ q tail, Selected c.tc val now act G (.path q) y → tail <+: extra →
      CoversCut c val entry act q tail L y)
    (hj : judgeLoc c.tc c.proves l (r.extend extra) = .disjoint)
    (w : Place) (hw : w ∈ x.places) (z : Place) (hz : z ∈ y.places) : R w z := by
  have doneIf (h : judgeLoc c.tc c.proves l r = .disjoint) : R w z :=
    cuts.apart _ _ (((compare f hx hy).2.2 (by simp [overlapsLoc, h])).1 w hw z hz)
  cases r with
  | path q =>
    cases l with
    | path p =>
      exact comparedPath cuts f roots ground opened hx.cut hy (short q extra hy (List.prefix_refl _)) hj w hw z hz
    | cover p i s _ =>
      have sep : separatedBefore c.tc c.proves p (q.extend extra) = true := by
        simp only [Loc.extend, judgeLoc] at hj
        split at hj
        · assumption
        · contradiction
      let n := min p.steps.length (q.extend extra).steps.length
      have judged : judge c.tc c.proves (p.take n) ((q.extend extra).take n) = .disjoint :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp sep).2
      by_cases le : n ≤ q.steps.length
      · have eq : (q.extend extra).take n = q.take n := by
          simp only [RPlace.extend, RPlace.take, List.take_append_of_le_length le]
        rw [eq] at judged
        exact cuts.apart _ _ ((f.disjoint (hx.shorten n) (hy.shorten n) judged).1 w hw z hz)
      obtain ⟨tail, inner, ht⟩ := take_extra q.steps extra n (by omega)
      have eq : (q.extend extra).take n = q.extend tail :=
        congrArg (RPlace.mk q.root) ht
      rw [eq] at judged
      exact comparedPath cuts f roots ground opened (hx.shorten n) hy (short q tail hy inner) judged w hw z hz
  | cover q j t _ =>
    cases l with
    | path => exact doneIf hj
    | cover p i s _ =>
      by_cases same : i = j
      · subst j
        have sep : judgeSteps c.tc c.proves p s (t ++ extra) true = .disjoint := by
          simpa [Loc.extend, judgeLoc] using hj
        rcases cuts.deep _ _ _ _ _ sep with near | passed
        · exact doneIf (by simp [judgeLoc, near])
        obtain ⟨start, hs, wf, a, ha, ma⟩ := hx.mapped
        obtain ⟨start', hs', _, b', hb, mb⟩ := hy.mapped
        have eq := Option.some.inj (hs'.symm.trans hs)
        subst start'
        have sibs : SibsO (some start) := by
          cases start with
          | one => trivial
          | elems base es' => exact (ov_range_ok (r := base.root) (keys := []) wf).1
        exact cuts.outside w z fun nfw nfz => passed start a b' w z sibs dx dy (ov_stepsFrom ha (shaped ha)).1
          (ov_stepsFrom hb (shaped hb)).1 (prefix_kind (Sel.matchesCapture_prefix mb))
          (.of_mem ((Sel.matchesCapture_prefix ma).places_subset hw) (ov_covers_refl w))
          ((Sel.matchesCapture_prefix mb).places_subset hz) nfw nfz
      · apply doneIf
        simpa [Loc.extend, judgeLoc, same] using hj

omit [DecidableEq Ty] in
/-- What holds of two places of one root only, both in no frozen value or
neither, is refuted of a place of none by refuting it of two of none. -/
private theorem side_by_side {b : Bool} {w z : Place} (same : b = true → w.root = z.root)
    (h : w.root.isFrozen = false → z.root.isFrozen = false → (b && !w.root.isFrozen) = false) :
    (b && !w.root.isFrozen) = false := by
  cases nf : w.root.isFrozen with
  | true => simp
  | false =>
    cases e : b with
    | false => rfl
    | true => simpa [e, nf] using h nf (same e ▸ nf)

omit [DecidableEq Ty] in
theorem encloses_prefix {a : Sel} (h : x.IsPrefix a) : Encloses (some a) x.places x.base? := by
  refine ⟨fun w hw _ => ⟨w, .inl (h.places_subset hw), ov_covers_refl w⟩, fun b hb _ => .inr ?_⟩
  rw [h.base_eq] at hb
  cases a with
  | one => cases hb
  | elems z es => cases hb; exact ⟨es, rfl⟩

/-- As `walks`, of whole selections: what lies under the end of the left walk
is above nothing the right one selects, and covers no base of it. -/
private theorem walksNoProper {start a b : Sel} (wf : rangesWellFormed now = true) (hs : SibsO (some start))
    (hd : .deref ∉ s) (hd' : .deref ∉ t)
    (ha : s.foldl (ovStep tc val now) (some start) = some a)
    (hb : t.foldl (ovStep tc val now) (some start) = some b)
    (le : ReachesDepth s t) (hx : Encloses (some a) x.places x.base?) (cap : y.IsPrefix b) : NoProper x y := by
  constructor
  · intro w hw z hz
    refine side_by_side (z := z) (b := machineRel.properPrefix w z) (fun h => ?_) ?_
    · simp only [machineRel, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1
    intro nw nz
    rw [walks wf hs hd hd' ha hb le (hx.1 w hw nw) (cap.places_subset hz) nw nz]
    rfl
  · intro w hw c hc
    refine side_by_side (w := w) (z := c.toPlace) (b := w.covers c)
      (fun h => (ov_covers_iff.mp h).1.symm) ?_
    intro nw nc
    obtain ⟨u, hu, cover⟩ := hx.1 w hw nw
    obtain ⟨sa, m, hm, da⟩ := ov_suffixDepth wf hs hd ha (walk_outside wf hs ha hu cover nw)
    rw [cap.base_eq] at hc
    have nb := (ov_base_frozen hc).symm.trans nc
    obtain ⟨_, n, hn, db⟩ := ov_suffixDepth wf hs hd' hb nb
    have bound := le _ _ _ hm hn
    have len := (ov_covers_iff.mp cover).2.length_le
    have du := ov_cell_depth sa hu
    have lt : c.path.length < w.path.length := by
      cases b with
      | one => cases hc
      | elems e es =>
        have eq : some e = some c := hc
        cases eq
        change c.path.length + 2 = start.pathDepth + n at db
        omega
    rw [ov_no_cover (p := w) (q := c.toPlace) lt]
    rfl

/-- An answer of the row about a path that goes on past `q` keeps what the
other path selects off the places above what `q` selects. -/
private theorem answerNoProper (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Cut c.tc val now act p x) (hy : Selected c.tc val now act G (.path q) y)
    (answer : c.proves (.apart p (q.extend extra)) = true) : NoProper x y := by
  have checked := ground _ _ answer
  by_cases param : ∃ b, q.root = .refParam b
  · obtain ⟨b, hq⟩ := param
    have root : (q.extend extra).root = q.root := rfl
    have pre : q.steps <+: (q.extend extra).steps := ⟨extra, rfl⟩
    cases hp : p.root with
    | binding => simp [apartGround, root, hp, hq] at checked
    | refParam a =>
      simp only [apartGround, root, hp, hq, Bool.and_eq_true] at checked
      obtain ⟨_, rows⟩ := checked.2
      obtain ⟨e, _, eOk⟩ := List.any_eq_true.mp rows
      obtain ⟨coverP, others⟩ := Bool.and_eq_true_iff.mp eOk
      obtain ⟨g, _, gOk⟩ := List.any_eq_true.mp others
      obtain ⟨gCovers, apart⟩ := Bool.and_eq_true_iff.mp gOk
      obtain ⟨coverQ, _⟩ := Bool.and_eq_true_iff.mp gCovers
      obtain ⟨u, v, hu, hv, apart, clear, _⟩ := compared_places apart
      have above := covered_steps (covered_prefix coverP).1
      obtain ⟨l, resolved, holds, rootL, preL⟩ := hx
      have cutX : Cut c.tc val now act e.path.place x :=
        ⟨l, resolved, holds, above.1.trans rootL, above.2.trans preL⟩
      have underU := cutX.facts.2.1
      rw [(rowPath_now (tc := c.tc) (val := val) e.path roots).trans hu] at underU
      exact covered_noProper f roots hy root.symm pre coverQ hu hv (query_apart apart hu hv) clear underU.outside
    | constant k =>
      simp only [apartGround, root, hp, hq, Bool.and_eq_true] at checked
      obtain ⟨g, _, ok⟩ := List.any_eq_true.mp checked.2
      obtain ⟨coverQ, apart⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨v, u, hv, hu, apart, _, clear⟩ := compared_places apart
      obtain ⟨l, resolved, holds, rootL, _⟩ := hx
      have cutX : Cut c.tc val now act ⟨.constant k, []⟩ x :=
        ⟨l, resolved, holds, hp.symm.trans rootL, List.nil_prefix⟩
      have underU := cutX.facts.2.1
      have hu' : concretize c.tc val now act ⟨.constant k, []⟩ = some u := hu
      rw [hu'] at underU
      exact covered_noProper f roots hy root.symm pre coverQ hu hv (query_apart apart hv hu).swap clear underU.outside
    | state s =>
      simp only [apartGround, root, hp, hq, Bool.and_eq_true] at checked
      have apart := (StatesApart.rootsBeside opened.1 checked.2.1 checked.2.2).swap
      refine noProper (rootsBeside_beside ?_ (hx.comparedAt roots) (hy.cut.comparedAt roots))
      show RootsBeside entry now act p.root q.root
      rw [hp, hq]
      exact apart
  · have short : ∀ name write e v, entryCovers c.tc c.proves name write (q.extend extra) e = true →
        concretize c.tc val entry act e.path.place = some v →
        entryCovers c.tc c.proves name write q e = true := by
      intro name write e v cover _
      exact (param ⟨e.path.param, (covered_steps (covered_prefix cover).1).1.symm⟩).elim
    rcases (groundedComparison (c := c) (q := q) opened checked short
        (hx.comparedAt roots) (hy.cut.comparedAt roots)).2 with
      ⟨_, _, _, _, _, _, hu, hv, _, hab⟩ | ⟨_, apart⟩
    · exact noProper (beside_under (query_apart hab hu.2.1 hv.2.1) (covering_encloses hu) (covering_encloses hv))
    · exact noProper (rootsBeside_beside apart (hx.comparedAt roots) (hy.cut.comparedAt roots))

/-- As `walksNoProper`, of two paths from one root. -/
private theorem pathPassed (f : Facts c.tc c.proves val entry now act) (hx : Cut c.tc val now act p x)
    (hy : Selected c.tc val now act G (.path q) y) (eq : p.root = q.root) (le : ReachesDepth p.steps q.steps) :
    NoProper x y := by
  obtain ⟨start, b, base, walk, cap⟩ := hy.origin
  obtain ⟨nd, enc, _⟩ := hx.facts
  obtain ⟨a, ha⟩ := present enc
  rw [ha] at enc
  rw [ov_conc_fold, eq, base] at ha
  have sibs := (ov_root_sibs (act := act) f.ranges q.root).1
  rw [base] at sibs
  exact walksNoProper f.ranges sibs (fun h => nd _ h rfl) hy.noDeref ha walk le enc.outside cap

private theorem pathNoProper (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Cut c.tc val now act p x) (hy : Selected c.tc val now act G (.path q) y)
    (hj : judge c.tc c.proves p (q.extend extra) = .disjoint) : NoProper x y := by
  by_cases eq : p.root = q.root
  · have sep : judgeSteps c.tc c.proves ⟨p.root, []⟩ p.steps (q.steps ++ extra) true = .disjoint := by
      simpa only [judge, RPlace.extend, ← eq, beq_self_eq_true, ↓reduceIte] using hj
    rcases depth_or_apart sep with near | le
    · exact noProper (f.disjoint hx hy.cut (by
        simpa only [judge, Loc.known, ← eq, beq_self_eq_true, ↓reduceIte] using near))
    exact pathPassed f hx hy eq le
  have sep : rootsApartFor p (q.extend extra) = true ∨ c.proves (.apart p (q.extend extra)) = true := by
    simp only [judge, show (q.extend extra).root = q.root from rfl, beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true, ↓reduceIte] at hj
    split at hj
    · exact .inl ‹_›
    split at hj
    · exact .inr ‹_›
    · contradiction
  rcases sep with apart | answer
  · have hr : rootsApart p.root q.root = true := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp apart).1).1
    have nd : .deref ∉ p.steps := fun h => hx.facts.1 _ h rfl
    have near : judge c.tc c.proves p q = .disjoint := by
      simp [judge, eq, rootsApartFor, hr, RPlace.hasDeref, nd, hy.noDeref]
    exact noProper (f.disjoint hx hy.cut near)
  · exact answerNoProper f roots ground opened hx hy answer

/-- Two paths of different roots are separated alike in either order, where the
answers on roots are. -/
private theorem judge_swap (sym : ∀ p q : RPlace Ty, pr (.apart p q) = pr (.apart q p)) (ne : p.root ≠ q.root)
    (h : judge tc pr p q = .disjoint) : judge tc pr q p = .disjoint := by
  have roots : rootsApart p.root q.root = rootsApart q.root p.root := by
    cases p.root <;> cases q.root <;> first
      | rfl
      | exact bne_comm
  have flat : rootsApartFor p q = rootsApartFor q p := by
    unfold rootsApartFor
    rw [roots, Bool.and_assoc, Bool.and_assoc, Bool.and_comm (!p.hasDeref)]
  unfold judge at h ⊢
  simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ↓reduceIte] at h
  simp only [beq_eq_false_iff_ne.mpr (Ne.symm ne), Bool.false_eq_true, ↓reduceIte]
  rw [← flat, sym q p]
  exact h

/-- Where the judgment separates a path that goes on past `r` from `l`, what
`l` selects is no place above what `r` selects, and covers no base of it. The
longer path need select nothing: a lookup it makes may fail. So a write apart
from what a contract reads through a reference leaves the reference valid
[EFF-5, REF-2]. The pair stands in the order EFF-5 compares it in; a window
part the contract names may be judged otherwise in the other order. -/
theorem cutNoProper (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (sym : ∀ p q : RPlace Ty, c.proves (.apart p q) = c.proves (.apart q p))
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r y)
    (dx : l.suffixResolved) (dy : r.suffixResolved)
    (hj : judgeLoc c.tc c.proves (r.extend extra) l = .disjoint) : NoProper x y := by
  have doneIf (h : judgeLoc c.tc c.proves r l = .disjoint) : NoProper x y :=
    noProper (swap ((compare f hy hx).2.2 (by simp [overlapsLoc, h])))
  cases r with
  | path q =>
    cases l with
    | path p =>
      have h : judge c.tc c.proves (q.extend extra) p = .disjoint := hj
      by_cases eq : q.root = p.root
      · have sep : judgeSteps c.tc c.proves ⟨q.root, []⟩ (q.steps ++ extra) p.steps true = .disjoint := by
          simpa only [judge, RPlace.extend, eq, beq_self_eq_true, ↓reduceIte] using h
        rcases depth_or_apart_left sep with near | le
        · exact doneIf (by simpa only [judgeLoc, judge, eq, beq_self_eq_true, ↓reduceIte] using near)
        exact pathPassed f hx.cut hy eq.symm le
      · exact pathNoProper f roots ground opened hx.cut hy (judge_swap sym eq h)
    | cover p i s _ =>
      have sep : separatedBefore c.tc c.proves p (q.extend extra) = true := by
        simp only [Loc.extend, judgeLoc] at hj
        split at hj
        · assumption
        · contradiction
      let n := min p.steps.length (q.extend extra).steps.length
      have judged : judge c.tc c.proves (p.take n) ((q.extend extra).take n) = .disjoint :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp sep).2
      by_cases le : n ≤ q.steps.length
      · have eq : (q.extend extra).take n = q.take n := by
          simp only [RPlace.extend, RPlace.take, List.take_append_of_le_length le]
        rw [eq] at judged
        exact noProper (f.disjoint (hx.shorten n) (hy.shorten n) judged)
      obtain ⟨tail, _, ht⟩ := take_extra q.steps extra n (by omega)
      have eq : (q.extend extra).take n = q.extend tail := congrArg (RPlace.mk q.root) ht
      rw [eq] at judged
      exact pathNoProper f roots ground opened (hx.shorten n) hy judged
  | cover q j t _ =>
    cases l with
    | path => exact doneIf hj
    | cover p i s _ =>
      by_cases same : i = j
      · subst j
        have sep : judgeSteps c.tc c.proves q (t ++ extra) s true = .disjoint := by
          simpa [Loc.extend, judgeLoc] using hj
        rcases depth_or_apart_left sep with near | le
        · exact doneIf (by simp [judgeLoc, near])
        obtain ⟨start, hs, wf, a, ha, ma⟩ := hx.mapped
        obtain ⟨start', hs', _, b', hb, mb⟩ := hy.mapped
        have eq := Option.some.inj (hs'.symm.trans hs)
        subst start'
        have sibs : SibsO (some start) := by
          cases start with
          | one => trivial
          | elems base es' => exact (ov_range_ok (r := base.root) (keys := []) wf).1
        exact walksNoProper f.ranges sibs dx dy (ov_stepsFrom ha (shaped ha)).1 (ov_stepsFrom hb (shaped hb)).1 le
          (encloses_prefix (Sel.matchesCapture_prefix ma)) (Sel.matchesCapture_prefix mb)
      · have ne : j ≠ i := fun h => same h.symm
        apply doneIf
        simpa [Loc.extend, judgeLoc, ne] using hj

/-- Compare a selected write to the elements whose range is being
projected. -/
theorem projected {b : RunBase} {es : List Place}
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r (.elems b es))
    (dx : l.suffixResolved) (dy : r.suffixResolved)
    (hj : judgeLoc c.tc c.proves l (r.extend extra) = .disjoint)
    (w : Place) (hw : w ∈ x.places) (z : Place) (hz : z ∈ es) :
    (machineRel.properPrefix w z && !w.root.isFrozen) = false :=
  comparedCut (R := fun w z => (machineRel.properPrefix w z && !w.root.isFrozen) = false) (L := True)
    ⟨fun _ _ h => (ov_no_prefix_of_clear h).1,
      fun w z => side_by_side (b := machineRel.properPrefix w z) fun h => by
        simp only [machineRel, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.1,
      fun _ _ _ _ _ h => (depth_or_apart h).imp_right
      fun le _ _ _ _ _ sibs hd hd' ha hb _ hw hz nfw nfz =>
        ov_outside (walks f.ranges sibs hd hd' ha hb le hw hz nfw nfz),
      fun _ _ _ h => ov_outside h⟩
    f roots ground opened hx hy dx dy (fun _ _ hy _ _ _ _ _ h sel => shorter roots hy h sel) hj w hw z hz

omit [DecidableEq Ty] in
/-- No row entry has a step that selects a slot. -/
private theorem row_step_plain {a : StepR Ty} (slot : a.isSlot = true ∨ a = .content) (e : RowEntry) :
    a ∉ (e.path.place (Ty := Ty)).steps := by
  intro mem
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp mem
  rcases slot with slot | slot <;> cases step <;> cases slot

/-- Compare a selected place with one place on the way of a judged path, just
before a slot or content step: it is not at or above that place. The path
itself may select nothing. -/
theorem before_slot {q₀ : Place} {a : StepR Ty}
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r (.one q₀))
    (dx : l.suffixResolved) (dy : r.suffixResolved) (slot : a.isSlot = true ∨ a = .content)
    (hj : judgeLoc c.tc c.proves l (r.extend (a :: extra)) = .disjoint)
    (w : Place) (hw : w ∈ x.places) : w.strikes q₀ = false := by
  refine comparedCut (y := .one q₀) (R := fun w z => w.strikes z = false) (L := False)
    ⟨fun _ _ h => (ov_no_prefix_of_clear h).2,
      fun w z => side_by_side (b := w.covers z) fun h => (ov_covers_iff.mp h).1.symm,
      fun _ _ _ _ _ h => (deeper_or_apart h).imp_right
      fun lt _ _ _ _ _ sibs hd hd' ha hb one hw hz nfw nfz =>
        ov_outside (walksDeeper f.ranges sibs hd hd' ha hb lt one hw hz nfw nfz),
      fun none => none.elim⟩
    f roots ground opened hx hy dx dy ?_ hj w hw q₀ (by simp [Sel.places])
  intro q tail _ inner name write e v cover _
  refine .inl ?_
  cases tail with
  | nil => simpa only [RPlace.extend, List.append_nil] using cover
  | cons b ts =>
    have same : b = a := by
      obtain ⟨_, eq⟩ := inner
      simpa using congrArg List.head? eq
    simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq] at cover ⊢
    let n := (e.path.place (Ty := Ty)).steps.length
    have le : n ≤ q.steps.length := by
      by_cases le : n ≤ q.steps.length
      · exact le
      have steps : (e.path.place (Ty := Ty)).steps = (q.steps ++ b :: ts).take n :=
        congrArg RPlace.steps (ov_judge_same (beq_iff_eq.mp cover.2))
      have found : (e.path.place (Ty := Ty)).steps[q.steps.length]? = some b := by
        rw [steps, List.getElem?_take, ite_eq_left (show q.steps.length < n by omega),
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      exact absurd (List.mem_of_getElem? found) (row_step_plain (by rw [same]; exact slot) e)
    refine ⟨⟨cover.1.1, le⟩, ?_⟩
    have cut : (q.extend (b :: ts)).take n = q.take n := by
      simp only [RPlace.take, RPlace.extend, List.take_append_of_le_length le]
    have near := cover.2
    rw [cut] at near
    exact near

omit [DecidableEq Ty] in
/-- A resolved reference argument contributes only projections below a
shared target identity. -/
theorem argumentSuffix {sa : AState Ty} (good : Joins.Good (fun _ => True) sa)
    (hd : .deref ∉ (writtenSteps c p).2) (mem : l ∈ resolve sa p) : l.suffixResolved := by
  unfold resolve at mem
  split at mem
  · rename_i name rest hr hs
    have nd : .deref ∉ rest := by
      cases hc : c.body.isRef name <;> simp [writtenSteps, holderOf, hr, hs, hc] at hd
      exact hd
    split at mem
    · rename_i holder found
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
      have suffix := (good.holders.paths holder (List.mem_of_find?_eq_some found) a ha).suffix
      cases a <;> simp [Loc.extend, Loc.suffixResolved, nd] at suffix ⊢
      exact suffix
    · obtain rfl := List.mem_singleton.mp mem
      trivial
  · obtain rfl := List.mem_singleton.mp mem
    trivial

omit [DecidableEq Ty] in
theorem extendSuffix (resolved : l.suffixResolved) (steps : List RowStep) :
    (l.extend (steps.map RowStep.toStepR)).suffixResolved := by
  cases l with
  | path => trivial
  | cover _ _ ss _ =>
    change .deref ∉ ss ++ steps.map RowStep.toStepR
    intro h
    rcases List.mem_append.mp h with here | there
    · exact resolved here
    · obtain ⟨a, _, he⟩ := List.mem_map.mp there
      cases a <;> cases he

omit [DecidableEq Ty] in
theorem stepsFrom_row (tc : TypeCells Ty) (val : Valuation) (u : Store)
    (x : Sel) (ss : List RowStep) :
    stepsFrom tc val u x (ss.map RowStep.toStepR) = rowReach ss (some x) := by
  have fold (o : Option Sel) :
      (ss.map RowStep.toStepR).foldl
        (fun acc s => acc.bind fun y => formationStep tc val u y s) o = rowReach ss o := by
    induction ss generalizing o with
    | nil => rfl
    | cons a rest ih =>
      have step : (o.bind fun y => formationStep tc val u y a.toStepR) = rowReadStep o a := by
        cases o with
        | none => rfl
        | some y => cases y <;> cases a <;> rfl
      simp only [List.map_cons, List.foldl_cons, step]
      exact ih _
  exact fold _

/-- Two entries of different reference parameters, each read below the
selection its actual made at one cut under one map: the judgment of the
two extended locations keeps each place the write selects off the other
entry's selection. A projection from captured elements selects no place,
and the write still misses every strict ancestor of those elements
[EFF-5, REF-2]. An ordinary call and a self-tail call compare their
argument pairs by this one argument. -/
theorem heldApart_frozen {e e' : RowPath} {v v' : Held} (hx : SibsO (some x)) (hy : SibsO (some y))
    (sx : v.sel? = some x) (sy : v'.sel? = some y) (frozen : x.inFrozen = true ∨ y.inFrozen = true) :
    (heldRowPlaces e (some v)).all (fun w => rowApartFrom w (some v') e') = true := by
  refine List.all_eq_true.mpr fun w hw => ?_
  cases nf : w.root.isFrozen with
  | true => simp [rowApartFrom, nf]
  | false =>
    have side := frozen.resolve_left (by rw [← row_side sx hx hw, nf]; intro h; cases h)
    have far : ∀ z : Place, z.root.isFrozen = true → w.root ≠ z.root := fun z hz e => by
      rw [e, hz] at nf
      cases nf
    have apart : (heldRowPlaces e' (some v')).all (fun z => !w.overlaps z) = true :=
      List.all_eq_true.mpr fun z hz => by
        rw [ov_overlaps_of_root (far z ((row_side sy hy hz).trans side))]
        rfl
    unfold rowApartFrom
    rw [nf, Bool.false_or]
    split
    · rename_i eq _
      cases eq
      refine List.all_eq_true.mpr fun z hz => ?_
      cases sy
      have ne := far z ((ov_place_frozen hy hz).trans side)
      simp [machineRel, ne]
    · exact apart

theorem heldApart {e e' : RowPath} {v v' : Held}
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r y)
    (dx : l.suffixResolved) (dy : r.suffixResolved)
    (sx : v.sel? = some x) (sy : v'.sel? = some y)
    (hj : judgeLoc c.tc c.proves (l.extend (e.steps.map RowStep.toStepR))
      (r.extend (e'.steps.map RowStep.toStepR)) = .disjoint) :
    (heldRowPlaces e (some v)).all (fun w => rowApartFrom w (some v') e') = true := by
  have noDeref (ss : List RowStep) : .deref ∉ (ss.map RowStep.toStepR : List (StepR Ty)) := by
    intro mem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp mem
    cases a <;> cases ha
  apply List.all_eq_true.mpr
  intro w hw
  cases nf : w.root.isFrozen with
  | true => simp [rowApartFrom, nf]
  | false =>
  change w ∈ ((rowSels e.steps v.sel?).map Sel.places).getD [] at hw
  rw [sx] at hw
  cases hx' : rowSels e.steps (some x) with
  | none => simp [hx'] at hw
  | some x' =>
    have hw' : w ∈ x'.places := by simpa [hx'] using hw
    have lx : Selected c.tc val now act G (l.extend (e.steps.map RowStep.toStepR)) x' :=
      hx.extend (noDeref _) ((stepsFrom_row _ _ _ _ _).trans (rowReach_of_sels hx'))
    have apart : (heldRowPlaces e' (some v')).all (fun z => !w.overlaps z) = true := by
      apply List.all_eq_true.mpr
      intro z hz
      change z ∈ ((rowSels e'.steps v'.sel?).map Sel.places).getD [] at hz
      rw [sy] at hz
      cases hy' : rowSels e'.steps (some y) with
      | none => simp [hy'] at hz
      | some y' =>
        have hz' : z ∈ y'.places := by simpa [hy'] using hz
        have ry : Selected c.tc val now act G (r.extend (e'.steps.map RowStep.toStepR)) y' :=
          hy.extend (noDeref _) ((stepsFrom_row _ _ _ _ _).trans (rowReach_of_sels hy'))
        have beside := (compare f lx ry).2.2 (by simp [overlapsLoc, hj])
        simp only [ov_unfrozen nf (beside.1 w hw' z hz'), Bool.not_false]
    cases v' with
    | owned | ref =>
      unfold rowApartFrom
      rw [nf, Bool.false_or]
      exact apart
    | range base es =>
      have eq : Sel.elems base es = y := Option.some.inj sy
      subst y
      have safe : es.all (fun z => !machineRel.properPrefix w z) = true := by
        apply List.all_eq_true.mpr
        intro z hz
        have miss := projected f roots ground opened lx hy (extendSuffix dx _) dy hj w hw' z hz
        simp only [ov_unfrozen nf miss, Bool.not_false]
      unfold rowApartFrom
      rw [nf, Bool.false_or]
      cases heq : e'.steps with
      | nil => exact apart
      | cons => exact safe

end Kernel.RowComparison
