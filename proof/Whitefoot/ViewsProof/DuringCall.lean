module

public import Whitefoot.LaunchPlaces
public import Whitefoot.ViewsProof.Overlap

/-!
# OWN-7's judgment at what a call reaches

Reading a last `next` as `free` and a last `last` as `filled`
(`Loc.duringCall`) keeps every separation the judgment finds by the steps of
two places of one root: `free` is separated from whatever `next` is, and
`filled` from whatever `last` is [WIN-2]. What separates two places by their
roots does not read their steps. Only a separation by the state's answer that
two places of different roots are apart may be lost, so
`locationsApart_duringCall` takes that answer of the paths read so.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {pr : Query T → Bool}

/-! ## One position -/

private theorem separates_if {c d s : Bool} {v : PosV}
    (h : (if c = true then PosV.identical else if d = true then .overlaps else if s = true then .overlaps else v) =
      .separates) : c = false ∧ d = false ∧ s = false ∧ v = .separates := by
  cases c <;> cases d <;> cases s <;> first | exact ⟨rfl, rfl, rfl, h⟩ | cases h

private theorem if_separates {c d s : Bool} {v : PosV} (hc : c = false) (hd : d = false) (hs : s = false)
    (hv : v = .separates) :
    (if c = true then PosV.identical else if d = true then .overlaps else if s = true then .overlaps else v) =
      .separates := by
  subst hc hd hs
  exact hv

private theorem unequal {a b : StepR T} (h : a ≠ b) : (a == b) = false := beq_eq_false_iff_ne.mpr h

private theorem next_left {base : RPlace T} {t : T} {b : StepR T}
    (h : stepJudge tc pr base (.part t .next) b = .separates) :
    stepJudge tc pr base (.part t .free) b = .separates := by
  cases b with
  | part u y =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    cases y with
    | next => cases v
    | free => cases v
    | last => exact if_separates (unequal (by intro e; cases e)) d s rfl
    | filled => exact if_separates (unequal (by intro e; cases e)) d s rfl
  | _ =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    exact if_separates (unequal (by intro e; cases e)) d s v

private theorem last_left {base : RPlace T} {t : T} {b : StepR T}
    (h : stepJudge tc pr base (.part t .last) b = .separates) :
    stepJudge tc pr base (.part t .filled) b = .separates := by
  cases b with
  | part u y =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    cases y with
    | last => cases v
    | filled => cases v
    | next => exact if_separates (unequal (by intro e; cases e)) d s rfl
    | free => exact if_separates (unequal (by intro e; cases e)) d s rfl
  | _ =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    exact if_separates (unequal (by intro e; cases e)) d s v

private theorem next_right {base : RPlace T} {t : T} {a : StepR T}
    (h : stepJudge tc pr base a (.part t .next) = .separates) :
    stepJudge tc pr base a (.part t .free) = .separates := by
  cases a with
  | part u y =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    cases y with
    | next => cases v
    | free => cases v
    | last => exact if_separates (unequal (by intro e; cases e)) d s rfl
    | filled => exact if_separates (unequal (by intro e; cases e)) d s rfl
  | _ =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    exact if_separates (unequal (by intro e; cases e)) d s v

private theorem last_right {base : RPlace T} {t : T} {a : StepR T}
    (h : stepJudge tc pr base a (.part t .last) = .separates) :
    stepJudge tc pr base a (.part t .filled) = .separates := by
  cases a with
  | part u y =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    cases y with
    | last => cases v
    | filled => cases v
    | next => exact if_separates (unequal (by intro e; cases e)) d s rfl
    | free => exact if_separates (unequal (by intro e; cases e)) d s rfl
  | _ =>
    obtain ⟨_, d, s, v⟩ := separates_if h
    exact if_separates (unequal (by intro e; cases e)) d s v

/-- A step separated from another stays so as a call reaches it. -/
theorem stepJudge_left {base : RPlace T} {a b : StepR T} (h : stepJudge tc pr base a b = .separates) :
    stepJudge tc pr base a.duringCall b = .separates := by
  cases a with
  | part t w =>
    cases w with
    | next => exact next_left h
    | last => exact last_left h
    | _ => exact h
  | _ => exact h

theorem stepJudge_right {base : RPlace T} {a b : StepR T} (h : stepJudge tc pr base a b = .separates) :
    stepJudge tc pr base a b.duringCall = .separates := by
  cases b with
  | part t w =>
    cases w with
    | next => exact next_right h
    | last => exact last_right h
    | _ => exact h
  | _ => exact h

/-! ## The steps of two places -/

theorem judgeSteps_left : ∀ (as bs : List (StepR T)) (base : RPlace T) (same : Bool),
    judgeSteps tc pr base as bs same = .disjoint → judgeSteps tc pr base (stepsDuringCall as) bs same = .disjoint
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => by simp [judgeSteps] at h
  | [a], b :: bs, base, same, h => by
    cases v : stepJudge tc pr base a b with
    | separates => simp [stepsDuringCall, judgeSteps, stepJudge_left v]
    | identical => cases bs <;> cases same <;> simp [judgeSteps, v] at h
    | transparent => cases bs <;> simp [judgeSteps, v] at h
    | overlaps => simp [judgeSteps, v] at h
  | a :: a' :: as, b :: bs, base, same, h => by
    cases v : stepJudge tc pr base a b with
    | separates => simp [stepsDuringCall, judgeSteps, v]
    | identical =>
      simp only [judgeSteps, v] at h
      simp only [stepsDuringCall, judgeSteps, v]
      exact judgeSteps_left (a' :: as) bs _ _ h
    | transparent =>
      simp only [judgeSteps, v] at h
      simp only [stepsDuringCall, judgeSteps, v]
      exact judgeSteps_left (a' :: as) bs _ _ h
    | overlaps => simp [judgeSteps, v] at h

theorem judgeSteps_right : ∀ (as bs : List (StepR T)) (base : RPlace T) (same : Bool),
    judgeSteps tc pr base as bs same = .disjoint → judgeSteps tc pr base as (stepsDuringCall bs) same = .disjoint
  | _, [], _, _, h => h
  | [], _ :: _, _, _, h => by simp [judgeSteps] at h
  | a :: as, [b], base, same, h => by
    cases v : stepJudge tc pr base a b with
    | separates => simp [stepsDuringCall, judgeSteps, stepJudge_right v]
    | identical => cases as <;> cases same <;> simp [judgeSteps, v] at h
    | transparent => cases as <;> simp [judgeSteps, v] at h
    | overlaps => simp [judgeSteps, v] at h
  | a :: as, b :: b' :: bs, base, same, h => by
    cases v : stepJudge tc pr base a b with
    | separates => simp [stepsDuringCall, judgeSteps, v]
    | identical =>
      simp only [judgeSteps, v] at h
      simp only [stepsDuringCall, judgeSteps, v]
      exact judgeSteps_right as (b' :: bs) _ _ h
    | transparent =>
      simp only [judgeSteps, v] at h
      simp only [stepsDuringCall, judgeSteps, v]
      exact judgeSteps_right as (b' :: bs) _ _ h
    | overlaps => simp [judgeSteps, v] at h

theorem judgeSteps_reached {as as' bs bs' : List (StepR T)} {base : RPlace T} {same : Bool} (ha : StepsReached as as')
    (hb : StepsReached bs bs') (h : judgeSteps tc pr base as bs same = .disjoint) :
    judgeSteps tc pr base as' bs' same = .disjoint := by
  have left : judgeSteps tc pr base as' bs same = .disjoint := by
    rcases ha with rfl | rfl
    · exact h
    · exact judgeSteps_left _ _ _ _ h
  rcases hb with rfl | rfl
  · exact left
  · exact judgeSteps_right _ _ _ _ left

omit [DecidableEq T] in
theorem stepsDuringCall_length : ∀ s : List (StepR T), (stepsDuringCall s).length = s.length
  | [] => rfl
  | [_] => rfl
  | _ :: t :: ss => congrArg (· + 1) (stepsDuringCall_length (t :: ss))

omit [DecidableEq T] in
/-- Steps cut before their end are unchanged, and cut at their end are read as
the call reaches them. -/
theorem stepsDuringCall_take : ∀ (s : List (StepR T)) (n : Nat), StepsReached (s.take n) ((stepsDuringCall s).take n)
  | [], _ => .inl rfl
  | _ :: _, 0 => .inl rfl
  | [_], _ + 1 => .inr (by simp [stepsDuringCall])
  | _ :: _ :: _, 1 => .inl rfl
  | a :: t :: ss, n + 2 => by
    rcases stepsDuringCall_take (t :: ss) (n + 1) with h | h
    · exact .inl (congrArg (a :: ·) h)
    · exact .inr (congrArg (a :: ·) h)

theorem stepsDuringCall_deref : ∀ s : List (StepR T), (stepsDuringCall s).contains .deref = s.contains .deref
  | [] => rfl
  | [s] => by
    cases s with
    | part t w => cases w <;> rfl
    | _ => rfl
  | a :: t :: ss => by
    show (a :: stepsDuringCall (t :: ss)).contains .deref = (a :: t :: ss).contains .deref
    rw [List.contains_cons, List.contains_cons, stepsDuringCall_deref (t :: ss)]

omit [DecidableEq T] in
theorem _root_.Kernel.StepsReached.take {a b : List (StepR T)} (h : StepsReached a b) (n : Nat) : StepsReached (a.take n) (b.take n) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact stepsDuringCall_take a n

omit [DecidableEq T] in
theorem _root_.Kernel.StepsReached.length {a b : List (StepR T)} (h : StepsReached a b) : b.length = a.length := by
  rcases h with rfl | rfl
  · rfl
  · exact stepsDuringCall_length a

theorem _root_.Kernel.StepsReached.deref {p p' : RPlace T} (h : StepsReached p.steps p'.steps) : p'.hasDeref = p.hasDeref := by
  unfold RPlace.hasDeref
  rcases h with h | h
  · rw [h]
  · rw [h, stepsDuringCall_deref]

/-! ## The state's answers in one store -/

section
variable {val : Valuation} {st : Store} {act : ActId}

/-- The state's answers, with the one that two places are apart replaced by
whether they are in the store. -/
def answersAt (tc : TypeCells T) (pr : Query T → Bool) (val : Valuation) (st : Store) (act : ActId)
    (q : Query T) : Bool :=
  if q.isApart then q.holds tc val st act else pr q

omit [DecidableEq T] in
theorem answersAt_partIndex : partIndex (answersAt tc pr val st act) = partIndex pr := by
  funext base w i
  cases w <;> rfl

omit [DecidableEq T] in
theorem answersAt_partRange : partRange (answersAt tc pr val st act) = partRange pr := by
  funext base w lo hi
  cases w <;> rfl

theorem answersAt_step (base : RPlace T) (a b : StepR T) :
    stepJudge tc (answersAt tc pr val st act) base a b = stepJudge tc pr base a b := by
  cases a <;> cases b <;> first
    | rfl
    | simp only [stepJudge, answersAt_partIndex, answersAt_partRange]

/-- The judgment of two step lists does not ask whether places are apart. -/
theorem answersAt_steps : ∀ (as bs : List (StepR T)) (base : RPlace T) (same : Bool),
    judgeSteps tc (answersAt tc pr val st act) base as bs same = judgeSteps tc pr base as bs same
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, base, same => by
    simp only [judgeSteps, answersAt_step, answersAt_steps as bs]

/-! ## Two places and two locations -/

/-- Two disjoint places stay so as a call reaches them, by answers that agree
on the steps of one root and say of the places as reached what the first
answers say of the places. -/
theorem judge_reached {pr' : Query T → Bool}
    (below : ∀ as bs base same, judgeSteps tc pr' base as bs same = judgeSteps tc pr base as bs same)
    {p q p' q' : RPlace T} (rp : p'.root = p.root) (rq : q'.root = q.root)
    (hp : StepsReached p.steps p'.steps) (hq : StepsReached q.steps q'.steps) (h : judge tc pr p q = .disjoint)
    (apart : p.root ≠ q.root → rootsApartFor p q = false → pr (.apart p q) = true → pr' (.apart p' q') = true) :
    judge tc pr' p' q' = .disjoint := by
  unfold judge at h ⊢
  have roots : rootsApartFor p' q' = rootsApartFor p q := by
    unfold rootsApartFor
    rw [rp, rq, hp.deref, hq.deref]
  rw [rp, rq, roots]
  by_cases same : p.root = q.root
  · have eq : (p.root == q.root) = true := beq_iff_eq.mpr same
    rw [ite_eq_left eq] at h ⊢
    rw [below]
    exact judgeSteps_reached hp hq h
  · have ne : ¬(p.root == q.root) = true := fun e => same (beq_iff_eq.mp e)
    rw [ite_eq_right ne] at h ⊢
    cases sep : rootsApartFor p q with
    | true => rfl
    | false =>
      rw [sep] at h
      cases says : pr (.apart p q) with
      | false =>
        rw [says] at h
        cases h
      | true =>
        rw [apart same sep says]
        rfl

theorem separatedBefore_reached {pr' : Query T → Bool}
    (below : ∀ as bs base same, judgeSteps tc pr' base as bs same = judgeSteps tc pr base as bs same)
    {a q a' q' : RPlace T} (ra : a'.root = a.root) (rq : q'.root = q.root)
    (ha : StepsReached a.steps a'.steps) (hq : StepsReached q.steps q'.steps) (h : separatedBefore tc pr a q = true)
    (apart : a.root ≠ q.root →
      rootsApartFor (a.take (min a.steps.length q.steps.length)) (q.take (min a.steps.length q.steps.length)) = false →
      pr (.apart (a.take (min a.steps.length q.steps.length)) (q.take (min a.steps.length q.steps.length))) = true →
      pr' (.apart (a'.take (min a'.steps.length q'.steps.length))
        (q'.take (min a'.steps.length q'.steps.length))) = true) :
    separatedBefore tc pr' a' q' = true := by
  rw [ha.length, hq.length] at apart
  simp only [separatedBefore, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rw [ha.length, hq.length, ra, rq, ha.deref, hq.deref]
  exact ⟨h.1, judge_reached below (p := a.take (min a.steps.length q.steps.length))
    (q := q.take (min a.steps.length q.steps.length)) (p' := a'.take (min a.steps.length q.steps.length))
    (q' := q'.take (min a.steps.length q.steps.length)) ra rq (ha.take _) (hq.take _) h.2 apart⟩

theorem judgeLoc_reached {pr' : Query T → Bool}
    (below : ∀ as bs base same, judgeSteps tc pr' base as bs same = judgeSteps tc pr base as bs same)
    {l r : Loc T} (hj : judgeLoc tc pr l r = .disjoint)
    (apart : ApartAnswered tc pr l r →
      pr' (.apart (comparedPaths l.duringCall r.duringCall).1 (comparedPaths l.duringCall r.duringCall).2) = true) :
    judgeLoc tc pr' l.duringCall r.duringCall = .disjoint := by
  cases l with
  | path p =>
    cases r with
    | path q =>
      show judge tc _ p.duringCall q.duringCall = .disjoint
      exact judge_reached below (p := p) (q := q) rfl rfl (.inr rfl) (.inr rfl) hj fun d n a => apart ⟨d, n, a⟩
    | cover b u s' _ =>
      have sep : separatedBefore tc pr b p = true := by
        by_cases h : separatedBefore tc pr b p = true
        · exact h
        · simp [judgeLoc, h] at hj
      exact ite_eq_left (separatedBefore_reached below (a := b) (q := p) (a' := b) (q' := p.duringCall)
        rfl rfl (.inl rfl) (.inr rfl) sep
        fun d n a => apart ⟨d, n, a⟩)
  | cover a t s _ =>
    cases r with
    | path q =>
      have sep : separatedBefore tc pr a q = true := by
        by_cases h : separatedBefore tc pr a q = true
        · exact h
        · simp [judgeLoc, h] at hj
      exact ite_eq_left (separatedBefore_reached below (a := a) (q := q) (a' := a) (q' := q.duringCall)
        rfl rfl (.inl rfl) (.inr rfl) sep
        fun d n a => apart ⟨d, n, a⟩)
    | cover b u s' _ =>
      by_cases eq : t = u
      · subst u
        simp only [judgeLoc, beq_self_eq_true, ite_true] at hj
        simp only [Loc.duringCall, judgeLoc, beq_self_eq_true, ite_true, below]
        exact judgeSteps_reached (.inr rfl) (.inr rfl) hj
      · have ne : ¬(t == u) = true := fun h => eq (beq_iff_eq.mp h)
        have sep : separatedBefore tc pr a b = true := by
          by_cases h : separatedBefore tc pr a b = true
          · exact h
          · simp [judgeLoc, eq, h] at hj
        exact (ite_eq_right ne).trans (ite_eq_left (separatedBefore_reached below (a := a) (q := b) (a' := a)
          (q' := b) rfl rfl (.inl rfl) (.inl rfl) sep
          fun d n a => apart ⟨d, n, a⟩))

/-- OWN-7 for two locations as the calls that name them reach them: where the
judgment separates the two at a state whose answers are true, what they select
with a last `next` as `free` and a last `last` as `filled` is apart outside frozen values, the base
of a range that selects nothing included, given that two places of different roots the state answers apart are apart
when read so. -/
theorem locationsApart_duringCall {targets : Nat × String → Option Sel} (cells : LawfulCells tc)
    (answers : ∀ q : Query T, q.isApart = false → pr q = true → q.holds tc val st act = true)
    (held : heldWellFormed st act = true) {l r : Loc T} (hj : judgeLoc tc pr l r = .disjoint)
    (apart : ApartAnswered tc pr l r →
      (Query.apart (comparedPaths l.duringCall r.duringCall).1 (comparedPaths l.duringCall r.duringCall).2).holds
        tc val st act = true)
    (hl : l.duringCall.heldAt tc val st act targets = true) (hr : r.duringCall.heldAt tc val st act targets = true)
    (tl : l.duringCall.targetHeld tc val st act targets = true)
    (tr : r.duringCall.targetHeld tc val st act targets = true) {x y : Sel}
    (hx : l.duringCall.select tc val st act targets = some x)
    (hy : r.duringCall.select tc val st act targets = some y) :
    x.Apart y := by
  have truly : ∀ q, answersAt tc pr val st act q = true → q.holds tc val st act = true := by
    intro q h
    unfold answersAt at h
    cases a : q.isApart with
    | true =>
      rw [a] at h
      exact h
    | false =>
      rw [a] at h
      exact answers q a h
  refine locationsApart (RowComparison.Facts.sameStore cells held (fun q yes => Query.answer_of_holds (truly q yes))).rows ?_ hl hr tl tr hx hy
  exact judgeLoc_reached answersAt_steps hj apart

open RowComparison Joins

/-- With no crossing, each step stays below its starting storage.
A run retains its base even if the selected list is empty. -/
private theorem plain_storage {ss : List (StepR T)} {x z : Sel}
    (ranges : rangesWellFormed st = true) (formed : SibsO (some z))
    (nd : .deref ∉ ss) (nc : .content ∉ ss)
    (walk : ss.foldl (ovStep tc val st) (some z) = some x) :
    z.storage.covers x.storage = true := by
  induction ss generalizing z with
  | nil =>
    cases walk
    exact ov_covers_refl _
  | cons a ss ih =>
    rw [List.foldl_cons] at walk
    cases step : ovStep tc val st (some z) a with
    | none => rw [step, ov_none] at walk; cases walk
    | some u =>
      have plain : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
      have no : a ≠ .content := fun e => nc (e ▸ List.mem_cons_self)
      have ok := ov_sibs_step (tc := tc) (val := val) ranges formed a
      rw [step] at walk ok
      refine ov_covers_trans ?_ (ih ok (fun h => nd (List.mem_cons_of_mem _ h))
        (fun h => nc (List.mem_cons_of_mem _ h)) walk)
      cases u with
      | one q =>
        obtain ⟨i, tail, eq⟩ := ov_below_step (tc := tc) (val := val) (st := st)
          formed plain no q (by rw [step]; exact ov_reach_one.mpr rfl)
        change z.storage.covers q = true
        rw [eq]
        exact ov_covers_below _ _
      | elems b es =>
        change z.storage.covers b.toPlace = true
        rw [ov_step_base (.inl plain) step]
        exact ov_covers_refl _

private theorem plain_cuts {p : RPlace T} {x y : Sel}
    (ranges : rangesWellFormed st = true) (nd : .deref ∉ p.steps) (nc : .content ∉ p.steps)
    (end_ : concretize tc val st act p = some x) (apart : x.Apart y)
    (k : Nat) (z : Sel) (hit : concretize tc val st act (p.take k) = some z) : y.clears z := by
  have prefix_ : (p.steps.take k).foldl (ovStep tc val st) (rootSel st act p.root) = some z := hit
  have ok := ov_sibs_fold (tc := tc) (val := val) ranges (p.steps.take k)
    (ov_root_sibs (act := act) ranges p.root).1
  rw [prefix_] at ok
  rw [ov_conc_fold, ← List.take_append_drop k p.steps, List.foldl_append, prefix_] at end_
  have above := plain_storage ranges ok (fun h => nd (List.mem_of_mem_drop h))
    (fun h => nc (List.mem_of_mem_drop h)) end_
  refine clears_iff.mpr fun w hw => ov_outside_of fun nf => Bool.eq_false_iff.mpr fun cov => ?_
  exact Bool.eq_false_iff.mp (ov_unfrozen nf (clears_iff.mp (clears_of_apart apart.swap) w hw))
    (ov_covers_trans cov above)

/-- On the paths available before content steps, the original apart
answer already protects both walks. Apply this at either width of the
comparison, with the joined valuation of the two members. -/
theorem launchApart_of_plain {l r : Loc T} {targets : Nat × String → Option Sel}
    (held : heldWellFormed st act = true)
    (hl : l.heldAt tc val st act targets = true) (hr : r.heldAt tc val st act targets = true)
    (left : .content ∉ l.known.steps) (right : .content ∉ r.known.steps)
    (old : (Query.apart (comparedPaths l r).1 (comparedPaths l r).2).holds tc val st act = true) :
    LaunchApart tc val st act (comparedPaths l r) := by
  have ranges := (Bool.and_eq_true_iff.mp held).2
  let plain (p : RPlace T) : Prop := StepR.deref ∉ p.steps ∧ StepR.content ∉ p.steps
  have trim {p : RPlace T} (h : plain p) (n : Nat) : plain (p.take n) :=
    ⟨fun mem => h.1 (List.mem_of_mem_take mem), fun mem => h.2 (List.mem_of_mem_take mem)⟩
  have a : plain l.known := ⟨fun h => noDeref (held_known hl) _ h rfl, left⟩
  have b : plain r.known := ⟨fun h => noDeref (held_known hr) _ h rfl, right⟩
  have both : plain (comparedPaths l r).1 ∧ plain (comparedPaths l r).2 := by
    cases l <;> cases r
    · exact ⟨a, b⟩
    · exact ⟨trim b _, trim a _⟩
    · exact ⟨trim a _, trim b _⟩
    · exact ⟨trim a _, trim b _⟩
  refine ⟨old, fun x y hx hy => ?_⟩
  have apart := query_apart old hx hy
  exact ⟨plain_cuts ranges both.1.1 both.1.2 hx apart, plain_cuts ranges both.2.1 both.2.2 hy apart.swap⟩

/-- Retain exactly the separation answers that also protect the two
walks. A cover's selected places inherit clearance from its known prefix. -/
theorem launchComparison (cells : LawfulCells tc)
    (answers : ∀ q : Query T, q.isApart = false → pr q = true → q.holds tc val st act = true)
    (held : heldWellFormed st act = true) {l r : Loc T} (hj : judgeLoc tc pr l r = .disjoint)
    (apart : ApartAnswered tc pr l r → LaunchApart tc val st act (comparedPaths l.duringCall r.duringCall))
    {targets : Nat × String → Option Sel} {x y : Sel}
    (hl : l.duringCall.heldAt tc val st act targets = true) (hr : r.duringCall.heldAt tc val st act targets = true)
    (tl : l.duringCall.targetHeld tc val st act targets = true)
    (tr : r.duringCall.targetHeld tc val st act targets = true)
    (hx : l.duringCall.select tc val st act targets = some x)
    (hy : r.duringCall.select tc val st act targets = some y) :
    ∃ test, RowFacts tc test val st st act ∧ RowsClear tc test val st act ∧
      judgeLoc tc test l.duringCall r.duringCall = .disjoint := by
  classical
  let ready := fun p : RPlace T => ∃ u, concretize tc val st act p = some u
  let checked := fun p q => LaunchApart tc val st act (p, q) ∧ ready p ∧ ready q
  let test : Query T → Bool := fun
    | .apart p q => decide (checked p q)
    | q => pr q
  have trueAnswer : ∀ q, test q = true → q.holds tc val st act = true := by
    intro q yes
    cases q with
    | apart p q =>
      have ok : checked p q := of_decide_eq_true yes
      exact ok.1.1
    | _ => exact answers _ rfl yes
  refine ⟨test, (Facts.sameStore cells held (fun q yes => Query.answer_of_holds (trueAnswer q yes))).rows, ?_, ?_⟩
  · intro p q k z y yes hit _ under
    obtain ⟨u, eu⟩ := selected_at_cut under
    have enc := under.facts.2.1.outside
    rw [eu] at enc
    refine clears_under ?_ enc
    rcases yes with yes | yes
    · have ok : checked p q := of_decide_eq_true yes
      obtain ⟨v, ev⟩ := ok.2.1
      exact (ok.1.2 v u ev eu).1 k z hit
    · have ok : checked q p := of_decide_eq_true yes
      obtain ⟨v, ev⟩ := ok.2.2
      exact (ok.1.2 u v eu ev).2 k z hit
  · have eq : noApart test = noApart pr := by
      funext q
      cases q <;> rfl
    have below : ∀ as bs base same, judgeSteps tc test base as bs same = judgeSteps tc pr base as bs same := by
      intro as bs base same
      rw [← noApart_steps (pr := test), eq, noApart_steps]
    have present {a : Loc T} {z : Sel} (ha : a.heldAt tc val st act targets = true)
        (ta : a.targetHeld tc val st act targets = true) (hz : a.select tc val st act targets = some z) :
        ready a.known ∧ ∀ n, ready (a.known.take n) := by
      have all := fun n => selected_at_cut (cut_of_held ha ta hz n)
      exact ⟨by simpa only [take_whole] using all a.known.steps.length, all⟩
    have left := present hl tl hx
    have right := present hr tr hy
    refine judgeLoc_reached below hj fun ans => ?_
    let ps := comparedPaths l.duringCall r.duringCall
    change decide (checked ps.1 ps.2) = true
    refine decide_eq_true (show checked ps.1 ps.2 from ⟨apart ans, ?_⟩)
    dsimp only [ps]
    cases l <;> cases r
    · exact ⟨left.1, right.1⟩
    · exact ⟨right.2 _, left.2 _⟩
    · exact ⟨left.2 _, right.2 _⟩
    · exact ⟨left.2 _, right.2 _⟩

end

end ViewsProof
end Kernel
