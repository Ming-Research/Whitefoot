import Whitefoot.CallProof.KeptPaths
import Whitefoot.CallProof.RowApart
import Whitefoot.ViewsProof.Covered

/-!
# A write that names a storage, from an activation to its caller [EFF-2, EFF-5]

`CoverNames` says that a written cover of an activation's function names a
storage (`OverlapAt.ReachesStorage`). A write shown at a node under a
reference parameter is under an entry of the function's row
(`cover_of_write`), and the call that began the activation shows a write that
names the storage in turn (`Linked.names`). At the activation whose argument
steps through the storage, no written cover names it: what the parameter
refers to lies strictly inside (`Inside`), so a cover of another parameter
would meet the argument (`CoversApart.spares`).
-/

namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T K C P : Type} [DecidableEq T]

/-! ## A selection strictly inside a storage -/

/-- What `x` selects lies below the storage at `w`, and is not all of it. A
range of its elements, an empty one included, does. -/
def Inside (x : Sel) (w : Place) : Prop :=
  (∀ p ∈ x.places, w.covers p = true ∧ p ≠ w) ∧ w.covers x.storage = true

theorem Inside.within {x : Sel} {w : Place} (h : Inside x w) : ¬ x.Outside w := by
  rintro ⟨same, base⟩
  have eq := same h.2
  cases x with
  | one q => exact (h.1 q List.mem_cons_self).2 eq
  | elems b es => exact base (congrArg some eq)

/-- So does all that a step from it lands in, a map's lengths included. -/
theorem Inside.cell {x : Sel} {w p : Place} (h : Inside x w) (hp : ovCell (some x) p) : w.covers p = true ∧ p ≠ w := by
  cases x with
  | one q =>
    rw [ov_cell_one.mp hp]
    exact h.1 q List.mem_cons_self
  | elems b es =>
    rcases ov_cell_elems.mp hp with mem | ⟨_, n, rfl⟩
    · exact h.1 p mem
    · have up : w.covers b.toPlace = true := h.2
      refine ⟨ov_covers_trans up (ov_covers_below b.toPlace _), fun e => ?_⟩
      have down : b.toPlace.covers w = true := by
        rw [← e]
        exact ov_covers_below b.toPlace _
      have len := congrArg (fun q : Place => q.path.length) (e.trans (covers_antisymm up down))
      simp [Place.below] at len

/-- A longer capture holds what a shorter one does. -/
theorem holds_prefix {x x' : Sel} {q : Place} (pre : x.IsPrefix x') (h : x.holds q = true) : x'.holds q = true := by
  obtain ⟨a, ha, cov⟩ := ov_holds_iff.mp h
  exact ov_holds_iff.mpr ⟨a, prefix_cell pre ha, cov⟩

theorem Inside.under {x y : Sel} {w : Place} (h : Inside y w) (enc : Encloses (some y) x.places x.base?) :
    Inside x w := by
  have place : ∀ q, Under (some y) q → w.covers q = true ∧ q ≠ w := by
    rintro q ⟨p, hp, cov⟩
    obtain ⟨up, ne⟩ := h.cell hp
    exact ⟨ov_covers_trans up cov, fun e => ne (covers_antisymm (e ▸ cov) up)⟩
  refine ⟨fun p hp => place p (enc.1 p hp), ?_⟩
  cases x with
  | one q => exact (place q (enc.1 q List.mem_cons_self)).1
  | elems b es =>
    rcases enc.2 b rfl with low | ⟨es', eq⟩
    · exact (place b low).1
    · cases eq
      exact h.2

theorem Inside.begins {x x' : Sel} {w : Place} (h : Inside x' w) (pre : x.IsPrefix x') : Inside x w :=
  ⟨fun p hp => h.1 p (pre.places_subset hp), by rw [(prefix_base pre).2]; exact h.2⟩

theorem Inside.root {x : Sel} {w : Place} (h : Inside x w) : x.storage.root = w.root :=
  (ov_covers_iff.mp h.2).1

section
variable {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId} {targets : Nat × String → Option Sel}

/-- Steps from one storage select strictly inside it. -/
theorem inside_steps {a : StepR T} {ts : List (StepR T)} {w : Place} {x : Sel} (hwf : rangesWellFormed st = true)
    (nd : .deref ∉ a :: ts) (h : stepsFrom tc val st (.one w) (a :: ts) = some x) : Inside x w := by
  have walk : (a :: ts).foldl (ovStep tc val st) (some (.one w)) = some x := fold_steps h
  obtain ⟨sibs, m, hm, depth⟩ := ov_suffixDepth hwf (sel := .one w) trivial nd walk
  have pos := depth_below hm rfl
  have enc := encloses_steps nd h (encloses_self (.one w))
  have deep : (Sel.one w).pathDepth = w.path.length := rfl
  have up : ∀ q, Under (some (.one w)) q → w.covers q = true := by
    rintro q ⟨p, hp, cov⟩
    rw [ov_cell_one.mp hp] at cov
    exact cov
  refine ⟨fun p hp => ⟨up p (enc.1 p hp), fun e => ?_⟩, ?_⟩
  · have len := ov_place_depth sibs hp
    rw [e] at len
    omega
  · cases x with
    | one q => exact up q (enc.1 q List.mem_cons_self)
    | elems b es =>
      rcases enc.2 b rfl with low | ⟨es', eq⟩
      · exact up b low
      · cases eq

/-- A resolved place that stands and goes on from one storage selects strictly
inside it. -/
theorem inside_place {r : SRoot} {as ts : List (StepR T)} {a : StepR T} {w : Place} {x : Sel}
    (hwf : rangesWellFormed st = true) (h : (⟨r, as ++ a :: ts⟩ : RPlace T).Stands tc val st act x)
    (hw : concretize tc val st act ⟨r, as⟩ = some (.one w)) : Inside x w := by
  obtain ⟨nd, bounds, shapes, hx⟩ := stands_iff.mp h
  exact inside_steps hwf (fun m => nd (List.mem_append_right _ m)) (steps_of_walk _ _ _ _ bounds shapes hw hx)

/-- What a path selects lies strictly inside each storage it steps through. -/
theorem inside_location {l l' : Loc T} {step : StepR T} {ts : List (StepR T)} {w : Place} {x : Sel}
    (hwf : rangesWellFormed st = true) (held : l.heldAt tc val st act targets = true)
    (target : l.targetHeld tc val st act targets = true) (sel : l.select tc val st act targets = some x)
    (through : (l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known)
    (hw : l'.select tc val st act targets = some (.one w)) : Inside x w := by
  rw [extend_append, List.singleton_append] at through
  have known : ∀ p : RPlace T, l' = .path p → l.known = p.extend (step :: ts) → Inside x w := by
    intro p e eq
    subst e
    have cut := ViewsProof.cut_of_held held target sel l.known.steps.length
    rw [ViewsProof.take_whole] at cut
    obtain ⟨y, sy, enc⟩ := cut_stands cut
    rw [eq] at sy
    exact (inside_place hwf (r := p.root) (as := p.steps) sy hw).under enc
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
      exact inside_steps hwf (fun m => F.noDeref (List.mem_append_right _ m)) rest
    · cases e

end

/-! ## A written cover that names a storage -/

variable [ContractReads K]

/-- A written cover of function `self` names the storage at `w` for activation
`act`: within its bounds and shapes `w` lies under what it selects, or it is
the window at `w`'s last or filled part. -/
def CoverNames (self : Boundary T K) (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId) (w : Place) :
    Prop :=
  ∃ (y : String) (ts : List (StepR T)), o.CoverAt self true y ts ∧
    ((∃ u, (⟨.refParam y, ts⟩ : RPlace T).Stands o.tc val st act u ∧ u.holds w = true) ∨
      ∃ (ts' : List (StepR T)) (t : T) (p : WinPart), ts = ts' ++ [.part t p] ∧ p.holdsLast = true ∧
        (⟨.refParam y, ts'⟩ : RPlace T).Stands o.tc val st act (.one w))

section
variable {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {st : Store} {act : ActId}

/-- No written cover names a storage that what a parameter refers to lies
strictly inside. -/
theorem _root_.Kernel.CoversApart.spares (H : CoversApart self o val st act) {k : Bool} {x : String}
    {xs : List (StepR T)} {u : Sel} {w : Place} (cx : o.CoverAt self k x xs) (hu : rootSel st act (.refParam x) = some u) (inside : Inside u w) :
    ¬ CoverNames self o val st act w := by
  rintro ⟨y, ts, cy, names⟩
  have start : (⟨.refParam x, xs.take 0⟩ : RPlace T).Stands o.tc val st act u := by
    rw [List.take_zero]
    exact stands_of_steps List.not_mem_nil hu rfl
  -- Nothing under the parameter's own referent holds the storage.
  have below : ∀ {X : Sel} {ss : List (StepR T)}, (⟨.refParam x, ss⟩ : RPlace T).Stands o.tc val st act X →
      X.holds w = true → False := by
    intro X ss hX under
    obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp under
    obtain ⟨nd, z, hz, steps⟩ := steps_of_stands hX
    obtain rfl : u = z := Option.some.inj (hu.symm.trans hz)
    obtain ⟨p, hp, c⟩ := cell_under (encloses_steps nd steps (encloses_self u)) hq
    obtain ⟨up, ne⟩ := inside.cell hp
    exact ne (covers_antisymm (ov_covers_trans c cov) up)
  by_cases same : x = y
  · subst same
    rcases names with ⟨X, hX, under⟩ | ⟨ts', t, p, _, _, hW⟩
    · exact below hX under
    · exact below hW (ov_holds_iff.mpr ⟨w, ov_cell_one.mpr rfl, ov_covers_refl w⟩)
  · have write : (k || true) = true := Bool.or_true _
    rcases names with ⟨X, hX, under⟩ | ⟨ts', t, p, rfl, last, hW⟩
    · obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp under
      have clear := clears_iff.mp (H.around k true x y xs ts cx cy same write 0 u X start hX) q hq
      rw [ov_covers_trans cov inside.2] at clear
      cases clear
    · refine inside.within ((H.removed k true x y xs ts' t p cx cy same write last w hW).1 0 u ?_ start)
      rw [List.take_zero]
      exact fun b hb => absurd hb List.not_mem_nil

/-- `covers_transfer`, of a cover that names a storage. -/
theorem names_transfer {o₀ : OverlapAt T} {v₀ : Valuation} {s₀ : Store} {a₀ : ActId} {w : Place}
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
  rcases names with ⟨X, hX, there⟩ | ⟨ts', t, p, rfl, last, hW⟩
  · have hX' := stands_alike hX shapes vals same
    rw [cells] at hX'
    exact .inl ⟨X, hX', there⟩
  · obtain ⟨us', rfl, shapes'⟩ := shapes_part shapes
    have len : ts'.length = us'.length := by
      have := congrArg List.length shapes'
      simpa using this
    have vals' := positions_take vals ts'.length
    rw [List.take_left, len, List.take_left] at vals'
    have hW' := stands_alike hW shapes' vals' same
    rw [cells] at hW'
    exact .inr ⟨us', t, p, rfl, last, hW'⟩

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
    (reaches : o.ReachesStorage val st act targets x.path w) : CoverNames self o val st act w := by
  obtain ⟨A, hA⟩ : ∃ A : PathAccess, A = { x with
      path := { root := .refParam y, steps := staticPrefix self.valueParams x.path.steps } } := ⟨_, rfl⟩
  have shown : A ∈ exhibited prog self b := by
    unfold exhibited
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr lt, List.mem_filterMap.mpr ⟨x, mem, ?_⟩⟩
    rw [hA]
    simp only [project, root]
  have row : ∃ e ∈ self.row, e.states A = true := by
    unfold eff2Check at exact_
    dsimp only at exact_
    split at exact_
    · cases exact_
    · rename_i none_
      have states := List.find?_eq_none.mp none_ A shown
      cases any : self.row.any (·.states A) with
      | false =>
        have fails : (!self.row.any (·.states A)) = true := by
          rw [any]
          rfl
        exact absurd fails states
      | true => exact List.any_eq_true.mp any
  obtain ⟨e, he, says⟩ := row
  unfold Entry.states at says
  obtain ⟨says, kind⟩ := Bool.and_eq_true_iff.mp says
  obtain ⟨name, steps⟩ := Bool.and_eq_true_iff.mp says
  have name : y = e.root := by
    rw [hA] at name
    exact SRoot.refParam.inj (eq_of_beq name)
  subst name
  have writes : (e.cat == .writes) = true := by
    rw [hA] at kind
    simpa [write] using kind
  have pre : e.steps <+: x.path.steps := by
    rw [hA] at steps
    exact (List.isPrefixOf_iff_prefix.mp steps).trans (ViewsProof.staticPrefix_prefix _ _)
  have cover : (true, ({ root := .refParam e.root, steps := e.steps } : CodePath)) ∈ comparedCovers self := by
    rw [← writes]
    exact row_cover he
  -- The cover resolves to a beginning of what the write's path does.
  have short : ∀ l, o.resolve x.path = some l → ∃ ts, (Loc.path ⟨.refParam e.root, ts⟩).CutOf l ∧
      o.CoverAt self true e.root ts := by
    intro l hl
    obtain ⟨l', hl', cutOf⟩ := cut x.path e.steps.length l hl
    have path : ({ x.path with steps := x.path.steps.take e.steps.length } : CodePath) =
        { root := .refParam e.root, steps := e.steps } := by
      have beginning := List.prefix_iff_eq_take.mp pre
      show (⟨x.path.root, x.path.steps.take e.steps.length⟩ : CodePath) = ⟨.refParam e.root, e.steps⟩
      rw [root, ← beginning]
    rw [path] at hl'
    obtain ⟨ts, rfl⟩ := own _ _ cover rfl hl'
    exact ⟨ts, cutOf, _, cover, rfl, hl'⟩
  obtain ⟨l, u, held, target, sel, how⟩ := reaches
  -- A beginning of the known prefix selects storage around what is selected.
  have around : ∀ {ts : List (StepR T)}, SRoot.refParam e.root = l.known.root → ts <+: l.known.steps →
      u.holds w = true → ∃ X, (⟨.refParam e.root, ts⟩ : RPlace T).Stands o.tc val st act X ∧ X.holds w = true := by
    intro ts er sub under
    obtain ⟨q, hq, cov⟩ := ov_holds_iff.mp under
    obtain ⟨X, sX, enc⟩ := cut_stands (ViewsProof.cut_of_held held target sel ts.length)
    have same : l.known.take ts.length = ⟨.refParam e.root, ts⟩ := by
      unfold RPlace.take
      rw [← er, ← List.prefix_iff_eq_take.mp sub]
    rw [same] at sX
    obtain ⟨p, hp, c⟩ := cell_under enc hq
    exact ⟨X, sX, ov_holds_iff.mpr ⟨p, hp, ov_covers_trans c cov⟩⟩
  have itself : (Sel.one w).holds w = true := ov_holds_iff.mpr ⟨w, ov_cell_one.mpr rfl, ov_covers_refl w⟩
  rcases how with ⟨res, under⟩ | ⟨t, p, last, res, rfl⟩
  · obtain ⟨ts, cutOf, at_⟩ := short l res
    refine ⟨e.root, ts, at_, .inl ?_⟩
    cases l with
    | path P => exact around cutOf.1 cutOf.2 under
    | cover a t s m => exact around cutOf.1 cutOf.2 under
  · obtain ⟨ts, cutOf, at_⟩ := short _ res
    refine ⟨e.root, ts, at_, ?_⟩
    cases l with
    | path P =>
      have er : SRoot.refParam e.root = P.root := cutOf.1
      have sub : ts <+: P.steps ++ [.part t p] := cutOf.2
      rcases List.prefix_concat_iff.mp sub with whole | sub
      · refine .inr ⟨P.steps, t, p, whole, last, ?_⟩
        rw [er]
        exact ⟨held, sel⟩
      · exact .inl (around er sub itself)
    | cover a t' s m => exact .inl (around cutOf.1 cutOf.2 itself)

end

/-! ## From an activation to the call that began it -/

section
variable {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId} {tg : Nat × String → Option Sel}
  {callee : Boundary T K} {ch : String → CodePath} {args : List CallArg}

/-- Where a written cover of the callee names a storage, a write the call
shows at the caller's node names it too, under the argument passed for the
cover's parameter. -/
theorem Linked.names (L : Linked og vg S ga tg callee args o v s a ch) {w : Place}
    (called : ∀ en ∈ callee.row, ∀ l l', o.resolve ⟨.refParam en.root, en.steps⟩ = some l →
      og.resolve (ch en.root) = some l' → ∃ l'', og.resolve { ch en.root with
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
  obtain ⟨e, l, u', write, _, in_, start, ⟨paths, arg⟩, entry, hl, _, _, _, _, go⟩ := L.lands cy hu
  obtain ⟨en, he, name, res, path⟩ := entry rfl
  subst name
  obtain ⟨l', hl'⟩ := called en he _ _ res hl
  rw [← path] at hl'
  obtain ⟨us, rfl, shapes, _, go⟩ := go l' hl'
  refine ⟨e, in_.resolve_right fun h => ?_, write, ⟨en.root, paths, arg, start⟩, ?_⟩
  · rw [write] at h
    cases h.1
  rcases names with ⟨X, hX, under⟩ | ⟨ts', t, p, rfl, last, hW⟩
  · obtain ⟨X', held, target, sel, pre⟩ := go ts.length X (by rw [List.take_length]; exact hX)
    rw [from_length shapes, List.take_length] at held target sel
    exact ⟨_, X', held, target, sel, .inl ⟨hl', holds_prefix pre under⟩⟩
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
  | read k rd own hk hr _ _ => exact ViewsProof.kept_noSummary (written.2 k hk rd hr)

end CallProof
end Kernel
