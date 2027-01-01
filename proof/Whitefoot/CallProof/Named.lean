module

public import Whitefoot.CallProof.KeptPaths
public import Whitefoot.ViewsProof.Written

/-!
# A write that names a storage, from an activation to its caller [EFF-2, EFF-5]

`CoverNames` says that a written cover of an activation's function names a
storage (`OverlapAt.ReachesStorage`). A write shown at a node under a
reference parameter is under an entry of the function's row
(`cover_of_write`), and the call that began the activation shows a write that
names the storage in turn (`Linked.names`). At the activation whose argument
steps through the storage, no written cover names it: what the parameter
refers to lies strictly inside (`Inside`), so a cover of another parameter
would meet the argument (`CoversApart.spares`). Each parameter with a written
cover is one the function's row names.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T K C P : Type} [DecidableEq T]

/-! ## A selection strictly inside a storage -/

/-- What `x` selects lies below the storage at `w`, and is not all of it. A
range of its elements, an empty one included, does. -/
structure Inside (x : Sel) (w : Place) : Prop where
  below : ∀ p ∈ x.places, w.covers p = true ∧ p ≠ w
  storage : w.covers x.storage = true
  ordinary : w.root.isFrozen = false

theorem Inside.within {x : Sel} {w : Place} (h : Inside x w) : ¬ x.Outside w := by
  rintro ⟨same, base⟩
  have eq := same h.2
  cases x with
  | one q => exact (h.1 q List.mem_cons_self).2 eq
  | elems b es => exact base b rfl eq

/-- So does every place a step from the selection lands in (`ovCell`). -/
theorem Inside.cell {x : Sel} {w p : Place} (h : Inside x w) (hp : ovCell (some x) p) :
    w.covers p = true ∧ p ≠ w := by
  cases x with
  | one q =>
    rw [ov_cell_one.mp hp]
    exact h.1 q List.mem_cons_self
  | elems b es =>
    rcases ov_cell_elems.mp hp with hp | ⟨_, n, rfl⟩
    · exact h.1 p hp
    · have up : w.covers b.toPlace = true := h.2
      refine ⟨ov_covers_trans up (ov_covers_below b.toPlace _), fun e => ?_⟩
      have len := (ov_covers_iff.mp up).2.length_le
      rw [← e] at len
      simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at len
      omega

theorem one_holds (w : Place) : (Sel.one w).holds w = true :=
  ov_holds_iff.mpr ⟨w, ov_cell_one.mpr rfl, ov_covers_refl w⟩

theorem Inside.outsideFrozen {x : Sel} {w : Place} (h : Inside x w) : x.inFrozen = false :=
  (ov_frozen_covers h.storage).trans h.ordinary

theorem Inside.under {x y : Sel} {w : Place} (h : Inside y w) (enc : Encloses (some y) x.places x.base?)
    (sx : SibsO (some x)) (nf : x.inFrozen = false) : Inside x w := by
  have place : ∀ q, Under (some y) q → w.covers q = true ∧ q ≠ w := by
    rintro q ⟨p, hp, cov⟩
    obtain ⟨up, ne⟩ := h.cell hp
    exact ⟨ov_covers_trans up cov, fun e => ne (covers_antisymm (e ▸ cov) up)⟩
  refine ⟨fun p hp => place p (enc.1 p hp ((ov_place_frozen sx hp).trans nf)), ?_, h.ordinary⟩
  cases x with
  | one q => exact (place q (enc.1 q List.mem_cons_self nf)).1
  | elems b es =>
    rcases enc.2 b rfl nf with low | ⟨_, es', eq, hp, _⟩
    · exact (place b low).1
    · cases eq
      simp only [Sel.storage, ← hp]
      exact h.2

theorem Inside.begins {x x' : Sel} {w : Place} (h : Inside x' w) (pre : x.IsPrefix x') : Inside x w :=
  ⟨fun p hp => h.1 p (pre.places_subset hp), by rw [(prefix_base pre).2]; exact h.2, h.ordinary⟩

section
variable {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId} {targets : Nat × String → Option Sel}

/-- Steps from one storage select strictly inside it. -/
theorem inside_steps {a : StepR T} {ts : List (StepR T)} {w : Place} {x : Sel} (hwf : rangesWellFormed st = true)
    (nd : .deref ∉ a :: ts) (h : stepsFrom tc val st (.one w) (a :: ts) = some x) (nf : x.inFrozen = false) : Inside x w := by
  have walk : (a :: ts).foldl (ovStep tc val st) (some (.one w)) = some x := fold_steps h
  obtain ⟨sibs, m, hm, depth⟩ := ov_suffixDepth hwf (sel := .one w) trivial nd walk nf
  have pos := depth_below hm rfl
  have enc := (encloses_steps nd h (encloses_self (.one w))).outside
  have deep : (Sel.one w).pathDepth = w.path.length := rfl
  have up : ∀ q, Under (some (.one w)) q → w.covers q = true := by
    rintro q ⟨p, hp, cov⟩
    rw [ov_cell_one.mp hp] at cov
    exact cov
  have ordinary : w.root.isFrozen = false := by
    cases f : w.root.isFrozen with
    | false => rfl
    | true => exact absurd (ov_fold_frozen hwf (sel := .one w) trivial nd walk (.inl f)) (by simp [nf])
  refine ⟨fun p hp => ⟨up p (enc.1 p hp ((ov_place_frozen sibs hp).trans nf)), fun e => ?_⟩, ?_, ordinary⟩
  · have len := ov_place_depth sibs hp
    rw [e] at len
    omega
  · cases x with
    | one q => exact up q (enc.1 q List.mem_cons_self nf)
    | elems b es =>
      rcases enc.2 b rfl nf with low | ⟨_, es', eq, _, _⟩
      · exact up b low
      · cases eq

/-- A resolved place that stands and goes on from one storage selects strictly
inside it. -/
theorem inside_place {r : SRoot} {as ts : List (StepR T)} {a : StepR T} {w : Place} {x : Sel}
    (hwf : rangesWellFormed st = true) (h : (⟨r, as ++ a :: ts⟩ : RPlace T).Stands tc val st act x)
    (hw : concretize tc val st act ⟨r, as⟩ = some (.one w)) (nf : x.inFrozen = false) : Inside x w := by
  obtain ⟨nd, bounds, shapes, hx⟩ := stands_iff.mp h
  exact inside_steps hwf (fun m => nd (List.mem_append_right _ m)) (steps_of_walk _ _ _ _ bounds shapes hw hx) nf

/-- What a path selects lies strictly inside each storage it steps through. -/
theorem inside_location {l l' : Loc T} {step : StepR T} {ts : List (StepR T)} {w : Place} {x : Sel}
    (hwf : rangesWellFormed st = true) (held : l.heldAt tc val st act targets = true)
    (target : l.targetHeld tc val st act targets = true) (sel : l.select tc val st act targets = some x)
    (through : (l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known)
    (hw : l'.select tc val st act targets = some (.one w)) (nf : x.inFrozen = false) : Inside x w := by
  rw [extend_append, List.singleton_append] at through
  have known : ∀ p : RPlace T, l' = .path p → l.known = p.extend (step :: ts) → Inside x w := by
    intro p e eq
    subst e
    have cut := ViewsProof.cut_of_held held target sel l.known.steps.length
    rw [ViewsProof.take_whole] at cut
    obtain ⟨y, sy, enc⟩ := cut_stands cut
    have ys : SibsO (some y) := by
      rw [← sy.2]
      exact ov_sibs_fold hwf _ (ov_root_sibs hwf _).1
    have xs : SibsO (some x) := by
      cases l with
      | path r =>
        rw [← sel]
        exact ov_sibs_fold hwf _ (ov_root_sibs hwf _).1
      | cover a t suf m =>
        obtain ⟨z, F⟩ := ViewsProof.fromTarget held target sel
        rw [← F.walk]
        exact ov_sibs_fold hwf _ (ViewsProof.formed_sibs F.formed).1
    have outside : y.inFrozen = false := by
      have low : ∀ q, Under (some y) q → q.root.isFrozen = false → y.inFrozen = false := by
        rintro q ⟨z, hz, cov⟩ f
        exact (ov_cell_frozen ys hz).symm.trans ((ov_frozen_covers cov).symm.trans f)
      cases x with
      | one q => exact low q (enc.1 q List.mem_cons_self nf) nf
      | elems b es =>
        rcases enc.2 b rfl nf with under | ⟨_, _, same, at_, _⟩
        · exact low b under nf
        · cases same
          exact (congrArg (fun q : Place => q.root.isFrozen) at_).trans nf
    rw [eq] at sy
    exact (inside_place hwf (r := p.root) (as := p.steps) sy hw outside).under enc xs nf
  cases l' with
  | path p =>
    refine known p rfl ?_
    rcases through with e | e
    · rw [← e]
      rfl
    · exact (Loc.path.inj e).symm
  | cover a t s measured =>
    rcases through with e | e
    · subst e
      obtain ⟨start, F⟩ := ViewsProof.fromTarget held target sel
      simp only [Loc.extend, Loc.heldAt, F.target, Option.all_some, Bool.and_eq_true] at held
      have steps := ViewsProof.stepsFrom_of_held held.2 F.walk
      obtain ⟨y, one, rest⟩ := from_append steps
      simp only [Loc.select, F.target] at hw
      have same : y = .one w := Option.some.inj ((fold_steps one).symm.trans hw)
      subst same
      exact inside_steps hwf (fun m => F.noDeref (List.mem_append_right _ m)) rest nf
    · cases e

end

/-! ## A written cover that names a storage -/

variable [TypeSys T] [ContractReads K]

def NamesAt (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (w : Place) (y : String) (ts : List (StepR T)) : Prop :=
    ((∃ u, (⟨.refParam y, ts⟩ : RPlace T).Stands o.tc val st act u ∧ u.holds w = true) ∨
      ∃ (ts' : List (StepR T)) (t : T) (p : WinPart), ts = ts' ++ [.part t p] ∧ p.holdsLast = true ∧
        (⟨.refParam y, ts'⟩ : RPlace T).Stands o.tc val st act (.one w))

/-- A written cover of function `self` names the storage at `w` for activation
`act`: within its bounds and shapes `w` lies under what it selects, or it is
the window at `w`'s last or filled part. -/
def CoverNames (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (w : Place) :
    Prop :=
  ∃ (y : String) (ts : List (StepR T)), o.CoverAt self true y ts ∧
    NamesAt o val st act w y ts

section
variable {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {st : Store} {act : ActId}

/-- No written cover names a storage that what a parameter refers to lies
strictly inside. -/
theorem _root_.Kernel.CoversApart.spares {ok : String → Prop} (H : CoversApart ok self o val st act)
    (named : ∀ e ∈ self.row, ok e.root) {k : Bool} {x : String} (kx : ok x) {xs : List (StepR T)} {u : Sel} {w : Place}
    (cx : o.CoverAt self k x xs) (hu : rootSel st act (.refParam x) = some u) (inside : Inside u w) :
    ¬ CoverNames self o val st act w := by
  rintro ⟨y, ts, cy, names⟩
  have ky : ok y := by
    obtain ⟨_, mem, root, _⟩ := cy
    obtain ⟨en, he, _, start⟩ := cover_write mem
    rw [SRoot.refParam.inj (root.symm.trans start)]
    exact named en he
  have start : (⟨.refParam x, xs.take 0⟩ : RPlace T).Stands o.tc val st act u := by
    rw [List.take_zero]
    exact stands_of_steps List.not_mem_nil hu rfl
  -- Nothing under the parameter's own referent holds the storage.
  have below : ∀ {X : Sel} {ss : List (StepR T)}, (⟨.refParam x, ss⟩ : RPlace T).Stands o.tc val st act X →
      X.holds w = true → False := by
    intro X ss hX there
    obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp there
    obtain ⟨nd, z, hz, steps⟩ := steps_of_stands hX
    obtain rfl : u = z := Option.some.inj (hu.symm.trans hz)
    obtain ⟨p, hp, c⟩ := cell_under (encloses_steps nd steps (encloses_self u)).outside hq
      ((ov_frozen_covers cov).symm.trans inside.ordinary)
    obtain ⟨up, ne⟩ := inside.cell hp
    exact ne (covers_antisymm (ov_covers_trans c cov) up)
  by_cases same : x = y
  · subst same
    rcases names with ⟨X, hX, there⟩ | ⟨ts', t, p, _, _, hW⟩
    · exact below hX there
    · exact below hW (one_holds w)
  · have write : (k || true) = true := Bool.or_true _
    rcases names with ⟨X, hX, there⟩ | ⟨ts', t, p, rfl, last, hW⟩
    · obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp there
      have clear : X.holds u.storage = false := (H.reached k true x y xs ts _ _ cx cy
        (.inl rfl) (.inl rfl) same kx ky write X (.inl hX)).2 0 u start inside.outsideFrozen
      rw [ov_holds_iff.mpr ⟨q, hq, ov_covers_trans cov inside.2⟩] at clear
      cases clear
    · refine inside.within ((H.removed k true x y xs ts' t p cx cy same kx ky write last w inside.ordinary hW).1 0 u ?_ start)
      rw [List.take_zero]
      exact fun b hb => absurd hb List.not_mem_nil

omit [TypeSys T] [ContractReads K] in
private theorem names_alike {o₀ : OverlapAt T} {v₀ : Valuation} {s₀ : Store} {a₀ : ActId} {w : Place}
    (frozen : ∀ x, st.root? (.frozen x) = s₀.root? (.frozen x))
    {y : String} {ts us : List (StepR T)} (names : NamesAt o val st act w y ts)
    (cells : o.tc = o₀.tc) (shapes : SameShapes ts us) (vals : SamePositions val v₀ ts us)
    (same : ∀ u, rootSel st act (.refParam y) = some u →
      rootSel s₀ a₀ (.refParam y) = some u ∧ u.RootsIn fun R => st.root? R = s₀.root? R) :
    NamesAt o₀ v₀ s₀ a₀ w y us := by
  rcases names with ⟨X, hX, there⟩ | ⟨ts', t, p, rfl, last, hW⟩
  · have hX' := stands_alike hX shapes vals same (closed_of_frozen frozen)
    rw [cells] at hX'
    exact .inl ⟨X, hX', there⟩
  · obtain ⟨us', rfl, shapes'⟩ := shapes_part shapes
    have len : ts'.length = us'.length := by
      have := congrArg List.length shapes'
      simpa using this
    have vals' := positions_take vals ts'.length
    rw [List.take_left, len, List.take_left] at vals'
    have hW' := stands_alike hW shapes' vals' same (closed_of_frozen frozen)
    rw [cells] at hW'
    exact .inr ⟨us', t, p, rfl, last, hW'⟩

/-- `covers_transfer`, of a cover that names a storage. -/
theorem names_transfer {o₀ : OverlapAt T} {v₀ : Valuation} {s₀ : Store} {a₀ : ActId} {w : Place}
    (frozen : ∀ x, st.root? (.frozen x) = s₀.root? (.frozen x))
    (h : CoverNames self o val st act w) (cells : o.tc = o₀.tc)
    (alike : ∀ w c x ts, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      o.resolve c = some (.path ⟨.refParam x, ts⟩) →
      ∃ us, o₀.resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us ∧ SamePositions val v₀ ts us)
    (refs : ∀ w c x u, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      rootSel st act (.refParam x) = some u →
      rootSel s₀ a₀ (.refParam x) = some u ∧ u.RootsIn fun R => st.root? R = s₀.root? R) :
    CoverNames self o₀ v₀ s₀ a₀ w := by
  obtain ⟨y, ts, ⟨c, hc, root, res⟩, names⟩ := h
  obtain ⟨us, res', shapes, vals⟩ := alike true c y ts hc root res
  have same := fun z hz => refs true c y z hc root hz
  refine ⟨y, us, ⟨c, hc, root, res'⟩, ?_⟩
  exact names_alike frozen names cells shapes vals same

/-- A write at a node, under a reference parameter of the function, that
reaches a storage is under a written cover that names it: the row states it
[EFF-2]. -/
theorem cover_of_write {prog : Prog T K} {b : BodyView T} {i : Nat} {x : PathAccess} {y : String} {w : Place}
    {targets : Nat × String → Option Sel} (exact_ : eff2Check prog self b = none) (lt : i < b.nodes.length)
    (mem : x ∈ nodeContributes prog b i) (write : x.write = true) (root : x.path.root = .refParam y)
    (cut : ∀ (a : CodePath) n l, o.resolve a = some l →
      ∃ l', o.resolve { a with steps := a.steps.take n } = some l' ∧ l'.CutOf l)
    (own : ∀ c l, (true, c) ∈ comparedCovers self → c.root = .refParam y → o.resolve c = some l →
      ∃ ts, l = .path ⟨.refParam y, ts⟩)
    (projection : ∀ n ≤ (anchorSteps x.path.steps).length,
      ProjectedCut o val (x.path.upTo n) ((b.rowAccess i x).path.upTo n))
    (nf : w.root.isFrozen = false) (reaches : o.ReachesStorage val st act targets x.path w) : CoverNames self o val st act w := by
  obtain ⟨e, he, name, steps, wrote⟩ := stated_by_row exact_ lt mem root
  subst name
  have writes : (e.cat == .writes) = true := by
    simp [wrote write]
  have pre := steps.trans (ViewsProof.staticPrefix_prefix _ _)
  have bound := ViewsProof.static_known self.valueParams (b.rowSteps i x)
  rw [ViewsProof.row_anchor] at bound
  have aligned := projection _ (Nat.le_trans steps.length_le bound)
  have path : (b.rowAccess i x).path.upTo e.steps.length = ⟨.refParam e.root, e.steps⟩ := by
    show (⟨x.path.root, (b.rowSteps i x).take e.steps.length⟩ : CodePath) = _
    rw [root, ← List.prefix_iff_eq_take.mp pre]
  rw [path] at aligned
  have cover : (true, ({ root := .refParam e.root, steps := e.steps } : CodePath)) ∈ comparedCovers self := by
    rw [← writes]
    exact row_cover he
  -- Take the physical prefix first, then transfer its selection to the declared entry.
  have short : ∀ l, o.resolve x.path = some l → ∃ ts, (Loc.path ⟨.refParam e.root, ts⟩).CutOf l ∧
      (NamesAt o val st act w e.root ts → CoverNames self o val st act w) := by
    intro l hl
    obtain ⟨l', hl', cutOf⟩ := cut x.path e.steps.length l hl
    have raw : o.resolve (x.path.upTo e.steps.length) = some l' := hl'
    rcases aligned with eq | ⟨r, ts, us, before, after, sh, vs⟩
    · have named := eq.symm.trans raw
      obtain ⟨ts, rfl⟩ := own _ _ cover rfl named
      exact ⟨ts, cutOf, fun h => ⟨_, _, ⟨_, cover, rfl, named⟩, h⟩⟩
    · obtain ⟨_, eq⟩ := own _ _ cover rfl after
      have rootEq := congrArg Loc.root eq
      change r = .refParam e.root at rootEq
      subst r
      rw [Option.some.inj (raw.symm.trans before)] at cutOf
      refine ⟨ts, cutOf, fun h => ⟨e.root, us, ⟨_, cover, rfl, after⟩, names_alike (fun _ => rfl) h rfl sh vs ?_⟩⟩
      exact fun _ hx => ⟨hx, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨l, u, held, target, sel, how⟩ := reaches
  -- A beginning of the known prefix selects storage around what is selected.
  have around : ∀ {ts : List (StepR T)}, SRoot.refParam e.root = l.known.root → ts <+: l.known.steps →
      u.holds w = true →
      ∃ X, (⟨.refParam e.root, ts⟩ : RPlace T).Stands o.tc val st act X ∧ X.holds w = true := by
    intro ts er sub there
    obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp there
    obtain ⟨X, sX, enc⟩ := cut_stands (ViewsProof.cut_of_held held target sel ts.length)
    have same : l.known.take ts.length = ⟨.refParam e.root, ts⟩ := by
      unfold RPlace.take
      rw [← er, ← List.prefix_iff_eq_take.mp sub]
    rw [same] at sX
    obtain ⟨p, hp, c⟩ := cell_under enc hq ((ov_frozen_covers cov).symm.trans nf)
    exact ⟨X, sX, ov_holds_iff.mpr ⟨p, hp, ov_covers_trans c cov⟩⟩
  rcases how with ⟨res, there⟩ | ⟨t, p, last, res, rfl⟩
  · obtain ⟨ts, cutOf, at_⟩ := short l res
    refine at_ (.inl ?_)
    cases l with
    | path P => exact around cutOf.1 cutOf.2 there
    | cover a t s m => exact around cutOf.1 cutOf.2 there
  · obtain ⟨ts, cutOf, at_⟩ := short _ res
    apply at_
    cases l with
    | path P =>
      have er : SRoot.refParam e.root = P.root := cutOf.1
      have sub : ts <+: P.steps ++ [.part t p] := cutOf.2
      rcases List.prefix_concat_iff.mp sub with whole | sub
      · refine .inr ⟨P.steps, t, p, whole, last, ?_⟩
        rw [er]
        exact ⟨held, sel⟩
      · exact .inl (around er sub (one_holds w))
    | cover a t' s m => exact .inl (around cutOf.1 cutOf.2 (one_holds w))

end

/-! ## From an activation to the call that began it -/

section
variable {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId} {tg : Nat × String → Option Sel}
  {callee : Boundary T K} {ch : String → CodePath} {args : List CallArg} {ok : String → Prop}

/-- Where a written cover of the callee names a storage, a write the call
shows at the caller's node names it too, under the argument passed for the
cover's parameter. -/
theorem Linked.names (L : Linked ok og vg S ga tg callee args o v s a ch) (named : ∀ e ∈ callee.row, ok e.root)
    {w : Place} (called : ∀ en ∈ callee.row, ∀ paths, callee.argument args en.root = some (.ref paths) →
      ∀ l l', o.resolve ⟨.refParam en.root, en.steps⟩ = some l → og.resolve (ch en.root) = some l' →
      ∃ l'', og.resolve { ch en.root with
        steps := (ch en.root).steps ++ en.steps.map (substStep callee args) } = some l'')
    (h : CoverNames callee o v s a w) :
    ∃ e ∈ callAccesses callee args, e.access.write = true ∧
      (∃ y paths, callee.argument args y = some (.ref paths) ∧ e.access.path.root = (ch y).root) ∧
      og.ReachesStorage vg S ga tg e.access.path w := by
  obtain ⟨y, ts, cy, names⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, rootSel s a (.refParam y) = some u := by
    rcases names with ⟨X, hX, _⟩ | ⟨ts', _, _, _, _, hW⟩
    · obtain ⟨_, u, hu, _⟩ := steps_of_stands hX
      exact ⟨u, hu⟩
    · obtain ⟨_, u, hu, _⟩ := steps_of_stands hW
      exact ⟨u, hu⟩
  have ky : ok y := by
    obtain ⟨_, mem, root, _⟩ := cy
    obtain ⟨en, he, _, start⟩ := cover_write mem
    rw [SRoot.refParam.inj (root.symm.trans start)]
    exact named en he
  obtain ⟨e, l, u', write, _, in_, start, ⟨paths, arg⟩, entry, hl, _, _, _, _, go⟩ := L.lands ky cy hu
  obtain ⟨en, he, name, res, path⟩ := entry rfl
  subst name
  obtain ⟨l', hl'⟩ := called en he paths arg _ _ res hl
  rw [← path] at hl'
  obtain ⟨us, rfl, shapes, _, go, _⟩ := go l' hl'
  refine ⟨e, in_.resolve_right fun h => ?_, write, ⟨en.root, paths, arg, start⟩, ?_⟩
  · rw [write] at h
    cases h.1
  rcases names with ⟨X, hX, there⟩ | ⟨ts', t, p, rfl, last, hW⟩
  · obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp there
    obtain ⟨X', held, target, sel, pre⟩ := go ts.length X (by rw [List.take_length]; exact hX)
    rw [from_length shapes, List.take_length] at held target sel
    exact ⟨_, X', held, target, sel, .inl ⟨hl', ov_holds_iff.mpr ⟨q, prefix_cell pre hq, cov⟩⟩⟩
  · obtain ⟨us', rfl, len⟩ := from_part shapes
    obtain ⟨X', held, target, sel, pre⟩ := go ts'.length (.one w) (by rw [List.take_left]; exact hW)
    obtain rfl := prefix_one pre
    rw [len, List.take_left] at held target sel
    exact ⟨_, _, held, target, sel, .inr ⟨t, p, last, by rw [extend_append]; exact hl', rfl⟩⟩

end

omit [DecidableEq T] in
/-- A cover names no unknown descendant, where the function's row and contract
do not. -/
theorem cover_noSummary {self : Boundary T K} (written : self.NamesNoSummary) {w : Bool} {c : CodePath}
    (h : (w, c) ∈ comparedCovers self) : c.steps.any RStep.isBelow = false := by
  obtain ⟨q, as_⟩ := (cover_compared h).2 [] fun _ => ⟨.refParam "", []⟩
  cases as_ with
  | row e he => exact written.1 e he
  | read rd own hr _ _ => exact ViewsProof.kept_noSummary (written.2 rd hr)

end CallProof
end Kernel
