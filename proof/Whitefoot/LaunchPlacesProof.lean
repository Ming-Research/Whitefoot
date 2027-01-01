module

public import Whitefoot.ArgumentPaths
public import Whitefoot.SourceLaunches
public import Whitefoot.ViewsProof.DuringCall
public import Whitefoot.ViewsProof.PositionWords

/-!
# What the judges separate at a launch is apart (part L12)

`launchesSeparate` proves the part of chapter 12's race statement that speaks
of non-overlap (`LaunchesSeparate`) for the reading `launchDenotes`, from
conditions that a reader's judges, answers and views meet (`LaunchPlaces.lean`).
The containers of all the places of a site are selected at one launching
machine, and each member's symbols are renamed apart from the other's, so the
proof is OWN-7's judgment in that machine's store under one valuation
(`ViewsProof.locationsApart_duringCall`).

`launchWordsApart` proves for the same reading that no place one member's
view writes overlaps an ordinary word another member reads to find a place
(`PositionReadsApart`).
-/

@[expose] public section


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

omit [DecidableEq T] in
theorem Loc.CutOf.rename {c l : Loc T} (cut : c.CutOf l) (g : Sym → Sym) :
    (c.mapSyms g).CutOf (l.mapSyms g) := by
  have mapped {ss ts : List (StepR T)} (h : ss <+: ts) :
      ss.map (StepR.mapSyms g) <+: ts.map (StepR.mapSyms g) := by
    obtain ⟨rest, rfl⟩ := h
    exact ⟨rest.map (StepR.mapSyms g), by rw [List.map_append]⟩
  cases c with
  | path p =>
    cases l <;> exact ⟨cut.1, mapped cut.2⟩
  | cover =>
    cases l with
    | path => exact cut.elim
    | cover => exact ⟨congrArg (RPlace.mapSyms g) cut.1, cut.2.1, mapped cut.2.2⟩

def Loc.ProtectedCuts (tc : TypeCells T) (v : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) (y : Sel) : Prop :=
  (∀ (c : Loc T) (z : Sel), c.CutOf l → c.select tc v st act targets = some z → y.clears z) ∧
    ∀ u, concretize tc v st act l.known = some u → ∀ z ∈ y.reach, ∀ b ∈ u.base?, z.strikes b = false

/-- A successful prefix of either member is read with that member's
symbols even when the comparison uses the joined valuation. -/
theorem Loc.clear_cuts {l r : Loc T} {y : Sel} {pr : Query T → Bool} {g : Sym → Sym}
    (facts : RowComparison.RowFacts tc pr w st st act) (rows : RowComparison.RowsClear tc pr w st act)
    (judged : judgeLoc tc pr (l.mapSyms g) r = .disjoint ∨ judgeLoc tc pr r (l.mapSyms g) = .disjoint)
    (same : ∀ i ∈ l.syms, w (g i) = v i)
    (hl : (l.mapSyms g).heldAt tc w st act targets = true)
    (tl : (l.mapSyms g).targetHeld tc w st act targets = true)
    (hr : r.heldAt tc w st act targets = true) (tr : r.targetHeld tc w st act targets = true)
    (hy : r.select tc w st act targets = some y) :
    Loc.ProtectedCuts tc v st act targets l y := by
  have transfer {c : Loc T} {z : Sel} (cut : c.CutOf l) (sel : c.select tc v st act targets = some z) :
      (c.mapSyms g).select tc w st act targets = some z := by
    rw [Loc.select_mapSyms, Loc.select_congr (v := w ∘ g) (w := v) c (fun i h => same i (ViewsProof.cut_syms cut i h))]
    exact sel
  constructor
  · intro c z cut sel
    have mapped := cut.rename g
    obtain ⟨hc, tc'⟩ := ViewsProof.cut_held mapped hl tl
    exact ViewsProof.cutClears facts rows judged mapped (ViewsProof.held_known hl) tl hc tc' hr tr
      (transfer cut sel) hy
  · intro u hu
    have cut : (Loc.path l.known).CutOf l := by cases l <;> exact ⟨rfl, List.prefix_refl _⟩
    refine ViewsProof.anchor_spares facts judged hl tl hr tr ?_ hy
    have hit := transfer cut (z := u) hu
    cases l <;> exact hit

end Symbols

/-! ## The theorem -/

variable {C P Q T : Type} [Code C P] [DecidableEq T] {env : Env} {J : Judges Q}

/-- The grounds needed by each comparison at this launch. A witness to
`SeparatedByTrue` can omit unrelated answers, including ones invalidated
by another member. The values must agree only on the symbols on that side. -/
structure LaunchGroundsAt (J : Judges Q) (r : LaunchReading P Q T) (m₀ : Machine P) (f : Frame P) : Prop where
  cells : LawfulCells (r.cells f.point)
  references : heldWellFormed (r.store m₀ f) f.act = true
  pair : ∀ p q ask l l' v v', r.Compared J m₀ f p q ask l l' v v' →
    r.Stands m₀ f v l.duringCall → r.Stands m₀ f v' l'.duringCall →
    let a := l.mapSyms (r.side p q false)
    let b := l'.mapSyms (r.side p q true)
    (∀ s ∈ l.syms, r.joined p q v v' (r.side p q false s) = v s) ∧
    (∀ s ∈ l'.syms, r.joined p q v v' (r.side p q true s) = v' s) ∧
    SeparatedByTrue (r.cells f.point) (r.answers f.point ask p q) (r.joined p q v v') (r.store m₀ f) f.act a b ∧
    (ApartAnswered (r.cells f.point) (r.answers f.point ask p q) a b →
      LaunchApart (r.cells f.point) (r.joined p q v v') (r.store m₀ f) f.act
        (comparedPaths a.duringCall b.duringCall))

theorem LaunchFactsHoldAt.grounds {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    (F : LaunchFactsHoldAt J r m₀ f) (widened : WidenedApartHoldsAt J r m₀ f) (own7 : SeparatesAt J r f.point) :
    LaunchGroundsAt J r m₀ f := by
  refine ⟨F.cells, F.references, ?_⟩
  intro p q ask l l' v v' compared sl sl'
  obtain ⟨left, right⟩ := F.joins _ _ _ _ _ _ _ compared
  obtain ⟨k, k', pair, _⟩ := id compared
  refine ⟨left, right, ⟨r.answers f.point ask p q,
    fun x yes => ⟨yes, fun no => F.answers _ _ _ _ _ _ _ compared x no yes⟩,
    (own7 k k' p q ask l l' pair).resolve_left (Bool.eq_false_iff.mp (F.made _ _ _ _ _ _ _ compared))⟩, ?_⟩
  intro answered
  by_cases same :
      comparedPaths (l.mapSyms (r.side p q false)).duringCall (l'.mapSyms (r.side p q true)).duringCall =
        comparedPaths (l.mapSyms (r.side p q false)) (l'.mapSyms (r.side p q true))
  · rw [same]
    exact F.apart _ _ _ _ _ _ _ compared answered sl sl'
  · exact widened _ _ _ _ _ _ _ compared answered same sl sl'

/-- What two places select at a launch is apart, each read under its own
member's values, where the judges separate them. -/
theorem LaunchGroundsAt.selected_cuts {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    (F : LaunchGroundsAt J r m₀ f)
    {k k' : Nat} {p q : Q} {ask : Option (List Stated)} {l l' : Loc T} {v v' : Valuation}
    (pair : r.Pair J f.point k k' p q ask l l') (hv : r.value m₀ f k p v) (hv' : r.value m₀ f k' q v')
    (sl : r.Stands m₀ f v l.duringCall) (sl' : r.Stands m₀ f v' l'.duringCall) {x y : Sel}
    (ex : l.duringCall.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = some x)
    (ey : l'.duringCall.select (r.cells f.point) v' (r.store m₀ f) f.act (r.targets m₀ f) = some y) :
    x.Apart y ∧
      Loc.ProtectedCuts (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) l.duringCall y ∧
      Loc.ProtectedCuts (r.cells f.point) v' (r.store m₀ f) f.act (r.targets m₀ f) l'.duringCall x := by
  have compared : r.Compared J m₀ f p q ask l l' v v' := ⟨k, k', pair, hv, hv'⟩
  obtain ⟨left, right, ⟨ans, yes, judged⟩, apart⟩ := F.pair _ _ _ _ _ _ _ compared sl sl'
  rw [← Loc.duringCall_syms l] at left
  rw [← Loc.duringCall_syms l'] at right
  let w := r.joined p q v v'
  have side {a : Loc T} {u : Valuation} {g : Sym → Sym} {z : Sel}
      (same : ∀ i ∈ a.duringCall.syms, w (g i) = u i)
      (stands : r.Stands m₀ f u a.duringCall)
      (sel : a.duringCall.select (r.cells f.point) u (r.store m₀ f) f.act (r.targets m₀ f) = some z) :
      r.Stands m₀ f w (a.mapSyms g).duringCall ∧
        (a.mapSyms g).duringCall.select (r.cells f.point) w (r.store m₀ f) f.act (r.targets m₀ f) = some z := by
    rw [Loc.duringCall_mapSyms]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Loc.heldAt_mapSyms, Loc.heldAt_congr (v := w ∘ g) (w := u) _ same]
      exact stands.held
    · rw [Loc.targetHeld_mapSyms, Loc.targetHeld_congr (v := w ∘ g) (w := u) _ same]
      exact stands.target
    · rw [Loc.select_mapSyms, Loc.select_congr (v := w ∘ g) (w := u) _ same]
      exact sel
  obtain ⟨a, ax⟩ := side (g := r.side p q false) left sl ex
  obtain ⟨b, by'⟩ := side (g := r.side p q true) right sl' ey
  obtain ⟨pr, facts, rows, sep⟩ := ViewsProof.launchComparison (pr := ans) F.cells
    (fun q no h => (yes q h).2 no) F.references judged
    (fun h => apart ⟨h.different, h.roots, (yes _ h.answer).1⟩) a.held b.held a.target b.target ax by'
  refine ⟨ViewsProof.locationsApart facts sep a.held b.held a.target b.target ax by', ?_⟩
  rw [Loc.duringCall_mapSyms, Loc.duringCall_mapSyms] at sep
  rw [Loc.duringCall_mapSyms] at a b ax by'
  exact ⟨Loc.clear_cuts (g := r.side p q false) facts rows (.inl sep) left a.held a.target b.held b.target by',
    Loc.clear_cuts (g := r.side p q true) facts rows (.inr sep) right b.held b.target a.held a.target ax⟩

theorem LaunchGroundsAt.selected_apart {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    (F : LaunchGroundsAt J r m₀ f)
    {k k' : Nat} {p q : Q} {ask : Option (List Stated)} {l l' : Loc T} {v v' : Valuation}
    (pair : r.Pair J f.point k k' p q ask l l') (hv : r.value m₀ f k p v) (hv' : r.value m₀ f k' q v')
    (sl : r.Stands m₀ f v l.duringCall) (sl' : r.Stands m₀ f v' l'.duringCall) {x y : Sel}
    (ex : l.duringCall.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = some x)
    (ey : l'.duringCall.select (r.cells f.point) v' (r.store m₀ f) f.act (r.targets m₀ f) = some y) :
    x.Apart y := by
  exact (F.selected_cuts pair hv hv' sl sl' ex ey).1

private theorem launching_of {c : C} {m m₀ : Machine P} {f : Frame P} {o : StrandId} {n : Nat}
    (L : Launched c env m o n m₀ f) : LaunchingAt c env m₀ f := by
  obtain ⟨st, members, cells, next, _, site, _⟩ := L.passed
  exact ⟨L.reached, L.raceFree, st, members, cells, next, site⟩

/-- Compare at the actual launch of a numbered path, before choosing an
endpoint reading. Both member indices refer to this same frame. -/
theorem LaunchGroundsAt.separation {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    (F : LaunchGroundsAt J r m₀ f) :
    SeparationSound J (fun _ _ => r.views f.point) (fun _ _ => launchDenotes r m₀ f) := by
  intro _ _ k k' p q x y ne hx hy says
  obtain ⟨lp, l, v, el, hv, sl, selx, ex, x, px, rfl⟩ := hx
  obtain ⟨lq, l', v', el', hv', sl', sely, ey, y, qy, rfl⟩ := hy
  have asked : ∃ ask, r.Asked J f.point k k' p q ask := by
    rcases says with h | ⟨lower, cl, b, rels, view, steps, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some rels, lower, cl, b, view, steps, h⟩
  obtain ⟨ask, asked⟩ := asked
  have clear := (F.selected_apart ⟨ne, lp, lq, asked, el, el'⟩ hv hv' sl sl' ex ey).1 x px y qy
  refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp clear ?_
  simp only [Place.clashes, r.frozen, Bool.and_eq_true] at over ⊢
  exact ⟨r.keeps _ _ _ _ over.1, over.2⟩

/-- The selection and its positioning word come from the same walk.
Following a handle can lead back to a frozen descriptor on that walk. -/
theorem launch_found_clear {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    {k : Nat} {p : Q} {x w : Place} (hf : (launchDenotes r m₀ f).found k p x w) :
    x.clashes w = false := by
  obtain ⟨_, l, v, _, _, sl, ⟨selx, ex, x, px, rfl⟩, _, wl, reads, sel, esel, w, mem, rfl⟩ := hf
  have word := ViewsProof.wordOf sl.held sl.target ex reads esel mem
  refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp (word.beside x px) ?_
  simp only [Place.clashes, r.frozen, Bool.and_eq_true] at over ⊢
  exact ⟨r.keeps _ _ _ _ over.1, over.2⟩

theorem LaunchGroundsAt.positions {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    (F : LaunchGroundsAt J r m₀ f) (spared : WritesSpareWordsAt r m₀ f) :
    PositionReadsApart J (fun _ _ => r.views f.point) (fun _ _ => launchDenotes r m₀ f) := by
  refine ⟨fun _ _ k k' p q w y ne words stands writes says => ?_, fun _ _ _ _ _ _ hf => ?_⟩
  · have notUnder := spared k k' p q w y words stands writes
    obtain ⟨lp, l, v, el, hv, sl, ⟨selx, ex⟩, wl, reads, sel, esel, w, mem, rfl⟩ := words
    obtain ⟨lq, l', v', el', hv', sl', sely, ey, y, qy, rfl⟩ := stands
    have protection : selx.Apart sely ∧
        Loc.ProtectedCuts (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) l.duringCall sely := by
      rcases says with h | ⟨cl, b, rels, view, steps, forth, back⟩
      · have h := F.selected_cuts (ask := none) ⟨ne, lp, lq, h, el, el'⟩ hv hv' sl sl' ex ey
        exact ⟨h.1, h.2.1⟩
      · rcases Nat.lt_or_gt_of_ne ne with lower | upper
        · have h := F.selected_cuts (ask := some rels) ⟨ne, lp, lq, ⟨lower, cl, b, view, steps, forth⟩, el, el'⟩
            hv hv' sl sl' ex ey
          exact ⟨h.1, h.2.1⟩
        · have h := F.selected_cuts (ask := some rels)
            ⟨ne.symm, lq, lp, ⟨upper, cl, b, view, steps, back⟩, el', el⟩ hv' hv sl' sl ey ex
          exact ⟨h.1.swap, h.2.2⟩
    have clear : w.covers y = false := by
      refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp notUnder ?_
      exact r.covers _ _ _ _ over
    have word := ViewsProof.wordOf_followed sl.held sl.target ex reads esel mem
    have safe : w.clashes y = false := by
      refine ov_clear_of fun _ nf => ov_outside_of fun _ => ViewsProof.word_apart word ?_ clear
      intro o owner
      refine ViewsProof.position_spares qy nf protection.1 ?_ ?_ owner
      · rintro p ⟨c, cut, hit⟩
        exact protection.2.1 c _ cut hit
      · exact fun u hit => protection.2.2 u hit y qy
    refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp safe ?_
    simp only [Place.clashes, r.frozen, Bool.and_eq_true] at over ⊢
    exact ⟨r.keeps _ _ _ _ over.1, over.2⟩
  · exact launch_found_clear hf

/-- For any code, at any of its launches: a run of statements, a counted loop
or one with a certificate. The places of both members are selected in the one
store of the launch, each under its own member's values. Only the launches that
led to `m` are asked for their grounds. -/
theorem launchesSeparateAt {c : C} {r : LaunchReading P Q T} {m : Machine P}
    (grounds : ∀ {o n u f}, Launched c env m o n u f → LaunchGroundsAt J r u f) :
    SeparationSound J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) := by
  intro o n k k' p q x y ne hx hy says
  obtain ⟨launch, xsel⟩ := hx
  obtain ⟨_, ysel⟩ := hy
  have L := launch.choose_spec
  unfold viewsAt at says
  rw [LaunchViews.launched_point L] at says
  exact (grounds L).separation o n k k' p q x y ne xsel ysel says

theorem launchesSeparate_of {c : C} {r : LaunchReading P Q T}
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) : LaunchesSeparate c env J r.views (launchDenotes r) :=
  fun _ _ _ _ _ _ => launchesSeparateAt fun L =>
    have at_ := launching_of L
    (facts _ _ at_).grounds (widened _ _ at_) (own7 _ _ at_)

/-- At launches leading to `m`, a positioning word can overlap a
listed writer or the selection it finds only in frozen storage. The two
certificate orders let either member supply the lower iteration. -/
theorem launchWordsApartAt {c : C} {r : LaunchReading P Q T} {m : Machine P}
    (grounds : ∀ {o n u f}, Launched c env m o n u f → LaunchGroundsAt J r u f)
    (spared : ∀ {o n u f}, Launched c env m o n u f → WritesSpareWordsAt r u f) :
    PositionReadsApart J (viewsAt c r.views m) (denotesAt c env (launchDenotes r) m) := by
  refine ⟨fun o n k k' p q w y ne hw hy writes says => ?_, fun o n k p x w hf => ?_⟩
  · obtain ⟨launch, words⟩ := hw
    obtain ⟨_, stands⟩ := hy
    have L := launch.choose_spec
    unfold viewsAt at writes says
    rw [LaunchViews.launched_point L] at writes says
    exact ((grounds L).positions (spared L)).1 o n k k' p q w y ne words stands writes says
  · obtain ⟨launch, found⟩ := hf
    have L := launch.choose_spec
    exact ((grounds L).positions (spared L)).2 o n k p x w found

theorem launchWordsApart_of {c : C} {r : LaunchReading P Q T}
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) (spared : WritesSpareWords c env r) :
    LaunchWordsApart c env J r.views (launchDenotes r) :=
  fun _ _ _ _ _ _ => launchWordsApartAt
    (fun L =>
      have at_ := launching_of L
      (facts _ _ at_).grounds (widened _ _ at_) (own7 _ _ at_))
    (fun L => spared _ _ (launching_of L))

theorem own7_at_launch {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (m₀ : Machine SourcePt) (f : Frame SourcePt) (launching : LaunchingAt c env m₀ f) :
    SeparatesAt J r f.point := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := launching
  obtain ⟨s, here, _⟩ := SiteCode.launch_row (c := c.code) row
  exact own7 f.point s here

/-- For a source's code with sites, of whichever form. -/
theorem launchesSeparate {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r) :
    LaunchesSeparate c env J r.views (launchDenotes r) :=
  launchesSeparate_of (own7_at_launch own7) facts widened

/-- `launchWordsApart_of` for a source's code with sites, of whichever form. -/
theorem launchWordsApart {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r)
    (spared : WritesSpareWords c env r) : LaunchWordsApart c env J r.views (launchDenotes r) :=
  launchWordsApart_of (own7_at_launch own7) facts widened spared

-- The axioms the theorems depend on, printed where they are built.
#print axioms launchesSeparate
#print axioms launchWordsApart

end Kernel
