import Whitefoot.OwnProofs.RowPrefixWindows

/-!
# Reading a captured length beside a write [REF-2, EFF-5]

A projection on a range has no address to compare with the write. The
elements themselves still need their enclosing storage. Compare the actual
range before projection, keeping the judgment on the full substituted path.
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

/-- The two walks start together. The left may be the anchor covering the
actual write. The right may have captured only a prefix of a page. -/
private theorem walks {start a b : Sel} {w z : Place}
    (wf : rangesWellFormed now = true) (hs : SibsO (some start))
    (hd : .deref ∉ s) (hd' : .deref ∉ t)
    (ha : s.foldl (ovStep tc val now) (some start) = some a)
    (hb : t.foldl (ovStep tc val now) (some start) = some b)
    (le : ReachesDepth s t) (hw : Under (some a) w) (hz : z ∈ b.places) :
    machineRel.properPrefix w z = false := by
  obtain ⟨sa, m, hm, da⟩ := ov_suffixDepth wf hs hd ha
  obtain ⟨sb, n, hn, db⟩ := ov_suffixDepth wf hs hd' hb
  obtain ⟨u, hu, cover⟩ := hw
  have len := (ov_covers_iff.mp cover).2.length_le
  have du := ov_place_depth sa (show u ∈ a.places from hu)
  have dz := ov_place_depth sb hz
  have bound := le _ _ _ hm hn
  have ge : z.path.length ≤ w.path.length := by omega
  simp [machineRel, Nat.not_lt.mpr ge]

omit [DecidableEq Ty] in
private theorem take_extra (s t : List (StepR Ty)) (n : Nat) (ge : s.length ≤ n) :
    ∃ tail, (s ++ t).take n = s ++ tail := by
  let cut := (s ++ t).take n
  have first : cut.take s.length = s := by
    rw [show cut = (s ++ t).take n from rfl, List.take_take, Nat.min_eq_left ge,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  exact ⟨cut.drop s.length, by simpa only [first] using (List.take_append_drop s.length cut).symm⟩

/-- A longer covering entry would have to take a row step from elements.
Such an entry could not have selected in the entry store. -/
private theorem shorter {b : Place} {es : List Place} {name : String} {write : Bool}
    {e : RowEntry} {v : Sel}
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (hy : Selected tc val now act G (.path q) (.elems b es))
    (cover : entryCovers tc pr name write (q.extend extra) e = true)
    (selects : concretize tc val entry act e.path.place = some v) :
    entryCovers tc pr name write q e = true := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq] at cover ⊢
  let n := (e.path.place (Ty := Ty)).steps.length
  have le : n ≤ q.steps.length := by
    by_cases le : n ≤ q.steps.length
    · exact le
    obtain ⟨tail, eq⟩ := take_extra q.steps extra n (by omega)
    have same := ov_judge_same (beq_iff_eq.mp cover.2)
    have steps : (e.path.place (Ty := Ty)).steps = q.steps ++ tail :=
      (congrArg RPlace.steps same).trans eq
    have root : (e.path.place (Ty := Ty)).root = q.root :=
      (congrArg RPlace.root same).trans rfl
    have present : concretize tc val now act e.path.place = some v := by
      rw [ov_conc_fold] at selects ⊢
      change (e.path.steps.map RowStep.toStepR).foldl (ovStep tc val entry)
        (rootSel entry act (.refParam e.path.param)) = some v at selects
      change (e.path.steps.map RowStep.toStepR).foldl (ovStep tc val now)
        (rootSel now act (.refParam e.path.param)) = some v
      rw [fold_rowSteps] at selects ⊢
      rw [roots]
      exact selects
    obtain ⟨walk, hw, captured⟩ := hy.exactPath
    have cap := Sel.matchesCapture_prefix (x := .elems b es) captured
    cases walk with
    | one => cases cap
    | elems base full =>
      cases tail with
      | nil =>
        rw [List.append_nil] at steps
        exact False.elim (le (Nat.le_of_eq (congrArg List.length steps)))
      | cons a ts =>
        have mem : a ∈ (e.path.place (Ty := Ty)).steps := by rw [steps]; simp
        obtain ⟨step, _, rfl⟩ := List.mem_map.mp mem
        rw [ov_conc_fold, root, steps, List.foldl_append, ← ov_conc_fold q, hw,
          List.foldl_cons, ovStep_rowStep] at present
        change ts.foldl (ovStep tc val now) none = some v at present
        rw [ovStep_foldl_none] at present
        contradiction
  refine ⟨⟨cover.1.1, le⟩, ?_⟩
  have cut : (q.extend extra).take n = q.take n := by
    simp only [RPlace.take, RPlace.extend, List.take_append_of_le_length le]
  have shorter := cover.2
  rw [cut] at shorter
  exact shorter

def Ground (c : Ctx Ty) (val : Valuation) (entry : Store) (act : ActId) : Prop :=
  ∀ p q, c.proves (.apart p q) = true →
    apartGround c.tc c.proves c.body val entry act p q = true

private theorem projectedPath {b : Place} {es : List Place}
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Cut c.tc val now act p x) (hy : Selected c.tc val now act G (.path q) (.elems b es))
    (hj : judge c.tc c.proves p (q.extend extra) = .disjoint)
    (w : Place) (hw : w ∈ x.places) (z : Place) (hz : z ∈ es) :
    machineRel.properPrefix w z = false := by
  by_cases eq : p.root = q.root
  · have sep : judgeSteps c.tc c.proves ⟨p.root, []⟩ p.steps (q.steps ++ extra) true = .disjoint := by
      simpa only [judge, RPlace.extend, ← eq, beq_self_eq_true, ↓reduceIte] using hj
    rcases depth_or_apart sep with short | le
    · exact (noProper (f.disjoint hx hy.cut (by
        simpa only [judge, Loc.known, ← eq, beq_self_eq_true, ↓reduceIte] using short))).1 w hw z hz
    obtain ⟨start, y, base, walk, cap⟩ := hy.origin
    obtain ⟨nd, enc, _⟩ := hx.facts
    obtain ⟨a, ha⟩ := present enc
    rw [ha] at enc
    rw [ov_conc_fold, eq, base] at ha
    have sibs := (ov_root_sibs (act := act) f.ranges q.root).1
    rw [base] at sibs
    exact walks f.ranges sibs (fun h => nd _ h rfl) hy.noDeref ha walk le (enc.1 w hw)
      (cap.places_subset hz)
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
    have short : judge c.tc c.proves p q = .disjoint := by
      simp [judge, eq, rootsApartFor, hr, RPlace.hasDeref, nd, hy.noDeref]
    exact (noProper (f.disjoint hx hy.cut short)).1 w hw z hz
  rcases (groundedComparison (c := c) (q := q) opened (ground _ _ answer)
      (fun _ _ _ _ h sel => shorter roots hy h sel)
      (hx.comparedAt roots) (hy.cut.comparedAt roots)).2 with
    ⟨_, _, _, _, _, _, hu, hv, _, hab⟩ | ⟨_, apart⟩
  case inr =>
    exact (noProper (rootsBeside_beside apart (hx.comparedAt roots) (hy.cut.comparedAt roots))).1 w hw z hz
  exact (noProper (beside_under (query_beside hab hu.2.1 hv.2.1)
    (covering_encloses hu) (covering_encloses hv))).1 w hw z hz

/-- Compare a selected write to the elements whose range is being
projected. The caller tested every resolution of the extended paths.
Only the coherent pair is used for the two walks. -/
theorem projected {b : Place} {es : List Place}
    (f : Facts c.tc c.proves val entry now act)
    (roots : ∀ a, rootSel now act (.refParam a) = rootSel entry act (.refParam a))
    (ground : Ground c val entry act) (opened : StatesOpened c.body entry now act)
    (hx : Selected c.tc val now act G l x) (hy : Selected c.tc val now act G r (.elems b es))
    (dx : l.suffixResolved) (dy : r.suffixResolved)
    (hj : judgeLoc c.tc c.proves l (r.extend extra) = .disjoint)
    (w : Place) (hw : w ∈ x.places) (z : Place) (hz : z ∈ es) :
    machineRel.properPrefix w z = false := by
  have doneIf (h : judgeLoc c.tc c.proves l r = .disjoint) :
      machineRel.properPrefix w z = false :=
    (noProper ((compare f hx hy).2.2 (by simp [overlapsLoc, h]))).1 w hw z hz
  cases r with
  | path q =>
    cases l with
    | path p => exact projectedPath (q := q) (extra := extra) f roots ground opened hx.cut hy hj w hw z hz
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
        exact (noProper (f.disjoint (hx.shorten n) (hy.shorten n) judged)).1 w hw z hz
      obtain ⟨tail, ht⟩ := take_extra q.steps extra n (by omega)
      have eq : (q.extend extra).take n = q.extend tail :=
        congrArg (RPlace.mk q.root) ht
      rw [eq] at judged
      exact projectedPath f roots ground opened (hx.shorten n) hy judged w hw z hz
  | cover q j t _ =>
    cases l with
    | path => exact doneIf hj
    | cover p i s _ =>
      by_cases same : i = j
      · subst j
        have sep : judgeSteps c.tc c.proves p s (t ++ extra) true = .disjoint := by
          simpa [Loc.extend, judgeLoc] using hj
        rcases depth_or_apart sep with short | le
        · exact doneIf (by simp [judgeLoc, short])
        obtain ⟨start, hs, wf, a, ha, ma⟩ := hx.mapped
        obtain ⟨start', hs', _, b', hb, mb⟩ := hy.mapped
        have eq := Option.some.inj (hs'.symm.trans hs)
        subst start'
        have sibs : SibsO (some start) := by
          cases start with
          | one => trivial
          | elems base es' => exact (ov_range_ok (r := base.root) (keys := []) wf).1
        exact walks f.ranges sibs dx dy (ov_stepsFrom ha (shaped ha)).1
          (ov_stepsFrom hb (shaped hb)).1 le
          ⟨w, (Sel.matchesCapture_prefix ma).places_subset hw, ov_covers_refl w⟩
          ((Sel.matchesCapture_prefix mb).places_subset hz)
      · apply doneIf
        simpa [Loc.extend, judgeLoc, same] using hj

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
/-- A row suffix never starts a new dereference. It extends the path
or the relative suffix of each location of the actual. -/
theorem resolve_row_subst (sa : AState Ty) (p : RPlace Ty) (d : RowPath) :
    resolve sa (d.subst p) =
      (resolve sa p).map (·.extend (d.steps.map RowStep.toStepR)) := by
  obtain ⟨r, xs⟩ := p
  cases r with
  | binding x =>
    cases xs with
    | nil =>
      cases hd : d.steps with
      | nil => simp [RowPath.subst, RPlace.extend, hd, resolve, Loc.extend]
      | cons a rest =>
        cases a <;> simp [RowPath.subst, RPlace.extend, hd, resolve, Loc.extend, RowStep.toStepR]
    | cons a rest =>
      cases a with
      | deref =>
        simp only [RowPath.subst, RPlace.extend, List.cons_append, resolve]
        cases sa.holders.find? (·.name == x) with
        | none => rfl
        | some g =>
          rw [List.map_map]
          apply congrArg (fun f : Loc Ty → Loc Ty => g.targets.map f)
          funext l
          cases l <;> simp [Function.comp_apply, Loc.extend, RPlace.extend, List.append_assoc]
      | _ => rfl
  | _ => rfl

omit [DecidableEq Ty] in
theorem stepsFrom_row (tc : TypeCells Ty) (val : Valuation) (u : Store)
    (x : Sel) (ss : List RowStep) :
    stepsFrom tc val u x (ss.map RowStep.toStepR) = rowSels ss (some x) := by
  have fold (o : Option Sel) :
      (ss.map RowStep.toStepR).foldl
        (fun acc s => acc.bind fun y => formationStep tc val u y s) o = rowSels ss o := by
    induction ss generalizing o with
    | nil => rfl
    | cons a rest ih =>
      have step : (o.bind fun y => formationStep tc val u y a.toStepR) = rowSel o a := by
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
  change w ∈ ((rowSels e.steps v.sel?).map Sel.places).getD [] at hw
  rw [sx] at hw
  cases hx' : rowSels e.steps (some x) with
  | none => simp [hx'] at hw
  | some x' =>
    have hw' : w ∈ x'.places := by simpa [hx'] using hw
    have lx : Selected c.tc val now act G (l.extend (e.steps.map RowStep.toStepR)) x' :=
      hx.extend (noDeref _) ((stepsFrom_row _ _ _ _ _).trans hx')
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
          hy.extend (noDeref _) ((stepsFrom_row _ _ _ _ _).trans hy')
        have beside := (compare f lx ry).2.2 (by simp [overlapsLoc, hj])
        simp only [beside.1 w hw' z hz', Bool.not_false]
    cases v' with
    | owned | ref => exact apart
    | range base es =>
      have eq : Sel.elems base es = y := Option.some.inj sy
      subst y
      have safe : es.all (fun z => !machineRel.properPrefix w z) = true := by
        apply List.all_eq_true.mpr
        intro z hz
        have miss := projected f roots ground opened lx hy (extendSuffix dx _) dy hj w hw' z hz
        simp only [miss, Bool.not_false]
      unfold rowApartFrom
      cases heq : e'.steps with
      | nil => exact apart
      | cons => exact safe

end Kernel.RowComparison
