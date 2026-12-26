import Whitefoot.SourceLaunches
import Whitefoot.ViewsProof.DuringCall

/-!
# What the judges separate at a launch is apart (part L12)

`launchesSeparate` proves the part of chapter 12's race statement that speaks
of non-overlap (`LaunchesSeparate`) for the reading `launchDenotes`, from
conditions that a reader's judges, answers and views meet (`LaunchPlaces.lean`).
The containers of all the places of a site are selected at one launching
machine, and each member's symbols are renamed apart from the other's, so the
proof is OWN-7's judgment in that machine's store under one valuation
(`ViewsProof.locationsApart_duringCall`).
-/

namespace Kernel

/-! ## Two valuations that agree on a location's symbols -/

section Symbols
variable {T : Type}

theorem StepR.duringCall_syms (s : StepR T) : s.duringCall.syms = s.syms := by cases s <;> rfl

theorem stepsDuringCall_syms :
    ∀ ss : List (StepR T), (stepsDuringCall ss).flatMap StepR.syms = ss.flatMap StepR.syms
  | [] => rfl
  | [s] => by simp only [stepsDuringCall, List.flatMap_cons, List.flatMap_nil, StepR.duringCall_syms]
  | s :: t :: ss => congrArg (s.syms ++ ·) (stepsDuringCall_syms (t :: ss))

/-- A location has during a call the symbols it has before. -/
theorem Loc.duringCall_syms (l : Loc T) : l.duringCall.syms = l.syms := by
  cases l with
  | path p => exact stepsDuringCall_syms p.steps
  | cover a t suffix measured => exact congrArg (a.steps.flatMap StepR.syms ++ ·) (stepsDuringCall_syms suffix)

variable [DecidableEq T] {tc : TypeCells T} {v w : Valuation} {st : Store} {act : ActId}
  {targets : Nat × String → Option Sel}

omit [DecidableEq T] in
theorem stepBound_congr (sel : Sel) (s : StepR T) (h : ∀ i ∈ s.syms, v i = w i) :
    sel.stepBound tc v st s = sel.stepBound tc w st s := by
  cases s with
  | index t i | segment t i | page t i => simp only [Sel.stepBound, h i (by simp [StepR.syms])]
  | range t lo hi => simp only [Sel.stepBound, h hi (by simp [StepR.syms])]
  | _ => rfl

theorem stepsHeld_congr : ∀ (ss : List (StepR T)) (sel : Sel), (∀ i ∈ ss.flatMap StepR.syms, v i = w i) →
    stepsHeld tc v st sel ss = stepsHeld tc w st sel ss
  | [], _, _ => rfl
  | s :: ss, sel, h => by
    have here : ∀ i ∈ s.syms, v i = w i := fun i hi => h i (List.mem_flatMap.mpr ⟨s, List.mem_cons_self, hi⟩)
    have rest : ∀ i ∈ ss.flatMap StepR.syms, v i = w i := fun i hi => by
      obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
      exact h i (List.mem_flatMap.mpr ⟨s', List.mem_cons_of_mem _ hs', hi'⟩)
    simp only [stepsHeld, stepBound_congr sel s here, stepShaped_congr sel s here, selStep_congr sel s here]
    cases selStep tc w st sel s with
    | none => rfl
    | some x => simp only [stepsHeld_congr ss x rest]

theorem RPlace.heldAt_congr (p : RPlace T) (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    p.heldAt tc v st act = p.heldAt tc w st act := by
  unfold RPlace.heldAt boundsHold
  rw [boundedIn_holds_congr p h, shapedAlong_congr p h]

theorem Loc.heldAt_congr (l : Loc T) (h : ∀ i ∈ l.syms, v i = w i) :
    l.heldAt tc v st act targets = l.heldAt tc w st act targets := by
  cases l with
  | path p => exact p.heldAt_congr h
  | cover a t suffix measured =>
    have anchor : a.heldAt tc v st act = a.heldAt tc w st act :=
      a.heldAt_congr fun i hi => h i (List.mem_append.mpr (.inl hi))
    have below : (fun sel => stepsHeld tc v st sel suffix) = fun sel => stepsHeld tc w st sel suffix :=
      funext fun sel => stepsHeld_congr suffix sel fun i hi => h i (List.mem_append.mpr (.inr hi))
    show (a.heldAt tc v st act && !suffix.contains .deref &&
        (targets t).all fun sel => stepsHeld tc v st sel suffix) =
      (a.heldAt tc w st act && !suffix.contains .deref && (targets t).all fun sel => stepsHeld tc w st sel suffix)
    rw [anchor, below]

theorem Loc.targetHeld_congr (l : Loc T) (h : ∀ i ∈ l.syms, v i = w i) :
    l.targetHeld tc v st act targets = l.targetHeld tc w st act targets := by
  cases l with
  | path p => rfl
  | cover a t suffix measured =>
    have anchor : concretize tc v st act a = concretize tc w st act a :=
      concretize_congr a fun i hi => h i (List.mem_append.mpr (.inl hi))
    have within : concretizesB tc v st act (.cover a t [] measured) =
        concretizesB tc w st act (.cover a t [] measured) := by
      funext q
      simp only [concretizesB, anchor]
    have cover : ∀ ts base, locSelects tc v st act (.cover a t [] measured) ts base =
        locSelects tc w st act (.cover a t [] measured) ts base := by
      intro ts base
      simp only [locSelects, within, anchor]
    simp only [Loc.targetHeld, cover]

theorem Loc.select_congr (l : Loc T) (h : ∀ i ∈ l.syms, v i = w i) :
    l.select tc v st act targets = l.select tc w st act targets := by
  cases l with
  | path p => exact concretize_congr p h
  | cover a t suffix measured =>
    exact foldl_selStep_congr suffix _ fun i hi => h i (List.mem_append.mpr (.inr hi))

end Symbols

/-! ## The theorem -/

variable {C P Q T : Type} [Code C P] [DecidableEq T] {env : Env} {J : Judges Q}

/-- For any code, at any of its launches: a run of statements, a counted loop
or one with a certificate. The places of both members are selected in the one
store of the launch, each under its own member's values. -/
theorem launchesSeparate_of {c : C} {r : LaunchReading P Q T}
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) : LaunchesSeparate c env J r.views (launchDenotes r) := by
  intro _ _ _ _ _ _ o n k k' p q x y ne hx hy says
  obtain ⟨launch, lp, l, v, el, hv, sl, selx, ex, x, px, rfl⟩ := hx
  obtain ⟨_, lq, l', v', el', hv', sl', sely, ey, y, qy, rfl⟩ := hy
  have L := launch.choose_spec
  have launching : LaunchingAt c env launch.choose.1 launch.choose.2 := by
    obtain ⟨st, members, cells, next, _, site, _⟩ := L.passed
    exact ⟨L.reached, L.raceFree, st, members, cells, next, site⟩
  have asked : ∃ ask, r.Asked J launch.choose.2.point k k' p q ask := by
    rcases says with h | ⟨lower, cl, b, rels, view, steps, h⟩
    · exact ⟨none, h⟩
    · unfold viewsAt at view
      rw [LaunchViews.launched_point L] at view
      exact ⟨some rels, lower, cl, b, view, steps, h⟩
  obtain ⟨ask, asked⟩ := asked
  have pair : r.Pair J launch.choose.2.point k k' p q ask l l' := ⟨ne, lp, lq, asked, el, el'⟩
  have compared : r.Compared J launch.choose.1 launch.choose.2 p q ask l l' v v' := ⟨k, k', pair, hv, hv'⟩
  have F := facts _ _ launching
  have judged := (own7 _ _ launching _ _ _ _ _ _ _ pair).resolve_left
    (Bool.eq_false_iff.mp (F.made _ _ _ _ _ _ _ compared))
  have left : ∀ s ∈ l.duringCall.syms, (r.joined p q v v' ∘ r.side p q false) s = v s := by
    rw [Loc.duringCall_syms]
    exact (F.joins _ _ _ _ _ _ _ compared).1
  have right : ∀ s ∈ l'.duringCall.syms, (r.joined p q v v' ∘ r.side p q true) s = v' s := by
    rw [Loc.duringCall_syms]
    exact (F.joins _ _ _ _ _ _ _ compared).2
  refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp ?_ (r.keeps _ _ _ _ over)
  refine ViewsProof.locationsApart_duringCall (val := r.joined p q v v')
    (targets := r.targets launch.choose.1 launch.choose.2) F.cells (F.answers _ _ _ _ _ _ _ compared)
    F.references judged (fun answered => ?_) ?_ ?_ ?_ ?_
    (x := selx) (y := sely) ?_ ?_ x px y qy
  · by_cases same : comparedPaths (l.mapSyms (r.side p q false)).duringCall (l'.mapSyms (r.side p q true)).duringCall =
        comparedPaths (l.mapSyms (r.side p q false)) (l'.mapSyms (r.side p q true))
    · rw [same]
      exact F.apart _ _ _ _ _ _ _ compared answered sl sl'
    · exact widened _ _ launching _ _ _ _ _ _ _ compared answered same sl sl'
  · rw [Loc.duringCall_mapSyms, Loc.heldAt_mapSyms,
      Loc.heldAt_congr (v := r.joined p q v v' ∘ r.side p q false) (w := v) _ left]
    exact sl.held
  · rw [Loc.duringCall_mapSyms, Loc.heldAt_mapSyms,
      Loc.heldAt_congr (v := r.joined p q v v' ∘ r.side p q true) (w := v') _ right]
    exact sl'.held
  · rw [Loc.duringCall_mapSyms, Loc.targetHeld_mapSyms,
      Loc.targetHeld_congr (v := r.joined p q v v' ∘ r.side p q false) (w := v) _ left]
    exact sl.target
  · rw [Loc.duringCall_mapSyms, Loc.targetHeld_mapSyms,
      Loc.targetHeld_congr (v := r.joined p q v v' ∘ r.side p q true) (w := v') _ right]
    exact sl'.target
  · rw [Loc.duringCall_mapSyms, Loc.select_mapSyms,
      Loc.select_congr (v := r.joined p q v v' ∘ r.side p q false) (w := v) _ left]
    exact ex
  · rw [Loc.duringCall_mapSyms, Loc.select_mapSyms,
      Loc.select_congr (v := r.joined p q v v' ∘ r.side p q true) (w := v') _ right]
    exact ey

/-- For a source's code with sites, of whichever form. -/
theorem launchesSeparate {c : SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r) :
    LaunchesSeparate c env J r.views (launchDenotes r) := by
  refine launchesSeparate_of (fun m₀ f launching => ?_) facts widened
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := launching
  obtain ⟨s, here, _⟩ := SiteCode.launch_row row
  exact own7 f.point s here

-- The axioms the theorem depends on, printed where it is built.
#print axioms launchesSeparate

end Kernel
