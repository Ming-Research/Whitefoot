module

public import Whitefoot.CallProof.RowHits

/-! # Selection through the entry spelling of a captured position -/

@[expose] public section


namespace Kernel
open CallProof

variable {T : Type} {v : Valuation} {ts us : List (StepR T)}

private theorem projectedWalk (tc : TypeCells T) (s : Store) (start : Option Sel)
    (sh : SameShapes ts us) (vs : SamePositions v v ts us) :
    ts.foldl (fun acc step => acc.bind fun z => selStep tc v s z step) start =
      us.foldl (fun acc step => acc.bind fun z => selStep tc v s z step) start := by
  induction ts generalizing us start with
  | nil =>
    cases us with
    | nil => rfl
    | cons => simp [SameShapes] at sh
  | cons a ts ih =>
    cases us with
    | nil => simp [SameShapes] at sh
    | cons b us =>
      simp only [SameShapes, SamePositions, List.map_cons, List.cons.injEq] at sh vs
      obtain ⟨ab, rest⟩ := sh
      obtain ⟨vals, later⟩ := vs
      rw [List.foldl_cons, List.foldl_cons, ih (us := us) _ rest later]
      cases start with
      | none => rfl
      | some z => simp only [Option.bind_some, sel_alike (z := z) (tc := tc) (st := s) ab vals]

private theorem projectedWord (tc : TypeCells T) (sh : SameShapes ts us) (vs : SamePositions v v ts us)
    {ss : List (StepR T)} (h : ss ∈ positionSteps tc ts) :
    ∃ uu ∈ positionSteps tc us, SameShapes ss uu ∧ SamePositions v v ss uu := by
  obtain ⟨k, a, w, ha, hw, rfl⟩ := ViewsProof.mem_positionSteps.mp h
  have eq : ts.map StepR.shape = us.map StepR.shape := sh
  have len : ts.length = us.length := by simpa using congrArg List.length eq
  have atK : (ts.map StepR.shape)[k]? = (us.map StepR.shape)[k]? := by rw [eq]
  rw [List.getElem?_map, List.getElem?_map, ha] at atK
  cases hb : us[k]? with
  | none => rw [hb] at atK; cases atK
  | some b =>
    rw [hb] at atK
    have same : a.shape = b.shape := Option.some.inj atK
    refine ⟨us.take k ++ [.measure w], ViewsProof.mem_positionSteps.mpr ⟨k, b, w, hb, ?_, rfl⟩,
      ?_, positions_append w (positions_take vs k)⟩
    · rw [← len, ← words_shape same]
      exact hw
    · unfold SameShapes
      rw [List.map_append, List.map_append, List.map_take, List.map_take, eq]

variable [DecidableEq T] {o : OverlapAt T} {p q : CodePath}

/-- Preserve both the immediate selection and the selection widened for
the duration of a call, including the words read by the positions. -/
theorem ProjectedCut.reached (h : ProjectedCut o v p q) {write : Bool} {l : Loc T}
    (mem : l ∈ o.reached write p) :
    ∃ u ∈ o.reached write q, l.root = u.root ∧ ∀ s a targets,
      l.select o.tc v s a targets = u.select o.tc v s a targets ∧
      l.duringCall.select o.tc v s a targets = u.duringCall.select o.tc v s a targets := by
  unfold OverlapAt.reached at mem ⊢
  rcases h with eq | ⟨root, ts, us, raw, named, sh, vs⟩
  · rw [← eq]
    exact ⟨l, mem, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  rw [raw] at mem
  rw [named]
  have select : ∀ {ss uu : List (StepR T)}, SameShapes ss uu → SamePositions v v ss uu →
      ∀ s a, concretize o.tc v s a ⟨root, ss⟩ = concretize o.tc v s a ⟨root, uu⟩ ∧
        concretize o.tc v s a ⟨root, stepsDuringCall ss⟩ = concretize o.tc v s a ⟨root, stepsDuringCall uu⟩ := by
    intro ss uu shapes vals s a
    refine ⟨projectedWalk o.tc s (rootSel s a root) shapes vals,
      projectedWalk o.tc s (rootSel s a root) ?_ (positions_during vals)⟩
    unfold SameShapes at shapes ⊢
    rw [steps_shape, steps_shape, shapes]
  rcases List.mem_cons.mp mem with rfl | word
  · exact ⟨_, List.mem_cons_self, rfl, fun s a _ => select sh vs s a⟩
  cases write with
  | true => cases word
  | false =>
    change l ∈ (positionSteps o.tc ts).map (fun ss => Loc.path ⟨root, ss⟩) at word
    obtain ⟨ss, hs, rfl⟩ := List.mem_map.mp word
    obtain ⟨uu, hu, shapes, vals⟩ := projectedWord o.tc sh vs hs
    refine ⟨.path ⟨root, uu⟩, List.mem_cons.mpr (.inr ?_), rfl, fun s a _ => select shapes vals s a⟩
    change Loc.path ⟨root, uu⟩ ∈ (positionSteps o.tc us).map (fun ss => Loc.path ⟨root, ss⟩)
    exact List.mem_map.mpr ⟨uu, hu, rfl⟩

theorem ProjectedCut.places (h : ProjectedCut o v p q) (s : Store) (a : ActId)
    (tg : Nat × String → Option Sel) : o.places v s a tg p = o.places v s a tg q := by
  unfold OverlapAt.places OverlapAt.selected
  rcases h with eq | ⟨root, ts, us, raw, named, sh, vs⟩
  · rw [eq]
  rw [raw, named, Option.bind_some, Option.bind_some]
  have eq : concretize o.tc v s a ⟨root, ts⟩ = concretize o.tc v s a ⟨root, us⟩ :=
    projectedWalk o.tc s (rootSel s a root) sh vs
  simp only [Loc.select, eq]

theorem ProjectedCut.atNode {P : Type} [PointReading P] {r : Realization T P} {m : Machine P} {f : Frame P}
    {fn : String} {i : Nat} {now : Store} {write : Bool} {z : Place}
    (h : ProjectedCut (r.states fn i) (r.val m f) p q) (mem : z ∈ r.reachedAt m now f fn i write p) :
    z ∈ r.reachedAt m now f fn i write q := by
  obtain ⟨l, hl, hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨u, hu, root, sel⟩ := h.reached hl
  refine List.mem_flatMap.mpr ⟨u, hu, ?_⟩
  rw [← root, ← (sel (formationStore m.store now f.readAct l.root) f.readAct (r.targets m f)).1]
  exact hit

theorem ProjectedCut.during (h : ProjectedCut o v p q) {s : Store} {a : ActId}
    {tg : Nat × String → Option Sel} {w : Bool} {d : Place}
    (hit : ∃ l ∈ o.reached w p, ∃ x, l.duringCall.select o.tc v s a tg = some x ∧
      ∃ z ∈ x.accessed w, z.covers d = true) :
    ∃ l ∈ o.reached w q, ∃ x, l.duringCall.select o.tc v s a tg = some x ∧
      ∃ z ∈ x.accessed w, z.covers d = true := by
  obtain ⟨l, hl, x, atX, rest⟩ := hit
  obtain ⟨u, hu, _, sel⟩ := h.reached hl
  exact ⟨u, hu, x, (sel s a tg).2.symm.trans atX, rest⟩

end Kernel
