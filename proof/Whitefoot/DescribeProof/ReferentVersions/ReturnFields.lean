module

public import Whitefoot.DescribeProof.ReferentVersions.ReturnedPaths
public import Whitefoot.DescribeProof.ReferentVersions.ChangedPaths
public import Whitefoot.DescribeProof.MeasureCuts
public import Whitefoot.DescribeProof.HeldReferences.Resolved

/-! # Static field and payload cuts at a return (#2263)

The terminal observation selects the payload in the argument store.
Above an outermost write the old version and the returned capture have
that same tag. A difference below the cut also witnesses that each field
index fits. A measure word is not a field of the enclosing value.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Writes DescribeProof

variable {σ : StateSetting} {w y : Owned} {s : Option Owned} {q : Path}
  {ty el : σ.Ty} {i : Nat} {idx : String → Option Int}

/-- Compare shapes only on the way to the replacement. The replacement
itself can change its tag and size. -/
structure ReturnShapes (w y : Owned) (s : Option Owned) (q : Path) : Prop where
  above : ∀ p, p <+: q → p ≠ q → writeShapeAt (some w) p = writeShapeAt s p ∧
    writeShapeAt (some w) p = writeShapeAt (some y) p ∧ (writeShapeAt (some w) p).join.isSome = true
  differs : w.at? q ≠ y.at? q

theorem ReturnShapes.of_takes {x : Owned} {p : Path}
    (before : CallWrites.Takes w x p) (after : CallWrites.Takes w y p)
    (pre : q <+: p) (diff : w.at? p ≠ y.at? p) : ReturnShapes w y (some x) q := by
  refine ⟨fun r h ne => ?_, ?_⟩
  · have strict : r ≠ p := fun eq => ne (prefix_antisymm h (by rw [eq]; exact pre))
    exact ⟨(before.above r (h.trans pre) strict).1, after.above r (h.trans pre) strict⟩
  · intro same
    apply diff
    obtain ⟨tail, rfl⟩ := pre
    rw [rel_at?_append, rel_at?_append, same]

/-- Recover the two comparisons from the very same selected row. -/
theorem return_shapes {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {h : Held} {r : String} {p : Path}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (laws : StateLaws σ) (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result) (capt : Captured st v a b r h)
    (old : (st.rootVer r).bind (contentValue (evalAll σ v st)) = some w)
    (actual : captureContents b.store h = some y) (path : PathAt st info v a.store r p)
    (first : ∀ z, PathAt st info v a.store r z → z <+: p → z = p)
    (pre : q <+: p) (diff : w.at? p ≠ y.at? p) :
    ReturnShapes w y (captureContents a.store h) q := by
  have after := takes_returned_path laws formed cover ret capt old actual path first
  obtain ⟨e, _, t, ps, _, places, rfl, z, hz, eq⟩ := path
  obtain ⟨_, _, _, x, _, _, _, ver, stored, _, _, alike⟩ := rowPlaces_spec places
  rw [old] at ver
  cases ver
  obtain ⟨_, atPath, same⟩ := alike z hz
  cases Option.some.inj (atPath.symm.trans eq)
  rw [capt.stored _ _ _ stored]
  exact ReturnShapes.of_takes (takes_of_alike same) after pre diff

theorem ReturnShapes.head (H : ReturnShapes w y s (i :: q)) (plain : ∀ m, w ≠ .keyed m) :
    w.tag? = s.bind Owned.tag? ∧ y.tag? = s.bind Owned.tag? ∧ i < w.partCount ∧ i < y.partCount := by
  obtain ⟨left, right, agg⟩ := H.above [] List.nil_prefix (List.cons_ne_nil _ _).symm
  rw [writeShapeAt_nil, writeShapeAt_nil] at left right
  rw [writeShapeAt_nil] at agg
  cases s with
  | none => cases left
  | some x =>
    have hx : w.shape = x.shape := shape_of_writeShape (Option.some.inj left)
    have hy : w.shape = y.shape := shape_of_writeShape (Option.some.inj right)
    have full : w.shape.isSome = true := by
      cases w
      case keyed m => exact False.elim (plain m rfl)
      all_goals first | rfl | cases agg
    have bound : i < w.partCount := by
      apply Nat.lt_of_not_ge
      intro large
      have other := large
      rw [(shape_parts hy).2] at other
      exact H.differs ((CallWrites.at_beyond full large q).trans
        (CallWrites.at_beyond (a := y) (hy ▸ full) other q).symm)
    exact ⟨(shape_parts hx).1, (shape_parts hy).1.symm.trans (shape_parts hx).1,
      bound, (shape_parts hy).2 ▸ bound⟩

theorem ReturnShapes.child {a b : Owned} (H : ReturnShapes w y s (i :: q))
    (left : w.at? [i] = some a) (right : y.at? [i] = some b) :
    ReturnShapes a b (s.bind (·.at? [i])) q := by
  have under (x : Owned) (r : Path) : x.at? (i :: r) = (x.at? [i]).bind (·.at? r) :=
    rel_at?_append x [i] r
  constructor
  · intro p pre ne
    have more : i :: p <+: i :: q := by
      obtain ⟨t, rfl⟩ := pre
      exact ⟨t, rfl⟩
    have facts := H.above (i :: p) more (fun eq => ne (List.cons.inj eq).2)
    have down : writeShapeAt s (i :: p) = writeShapeAt (s.bind (·.at? [i])) p :=
      congrArg (Option.map Owned.writeShape) (CallWrites.at_append s [i] p)
    rw [down, writeShapeAt_some w, writeShapeAt_some y, under w p, under y p, left, right,
      Option.bind_some, Option.bind_some] at facts
    exact facts
  · intro eq
    apply H.differs
    rw [under w q, under y q, left, right, Option.bind_some, Option.bind_some, eq]

private theorem single_step {step : SStep} (laws : StateLaws σ) (typed : σ.typed w ty = true)
    (room : i < w.partCount)
    (part : ((Writes.stepAt idx step).bind fun o => ObservationStep.part σ w ty o) = some ([i], el)) :
    ∃ a, w.at? [i] = some a ∧ σ.typed a el = true ∧ walkPath σ idx w ty [step] = some ([i], el) := by
  have walk : walkPath σ idx w ty [step] = some ([i], el) := by
    rw [ReferencesSelect.walk_cons, part]
    simp only [Option.bind_some, ReferencesSelect.room_one, decide_eq_true room, Bool.and_true]
    cases w.at? [i] <;> rfl
  obtain ⟨a, held, ok⟩ := LedAlike.walk_present laws typed walk
  exact ⟨a, held, ok, walk⟩

def WalksBoth (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (w y : Owned) (q : Path) : Prop :=
  ∃ path el, walkPath σ idx w ty path = some (q, el) ∧ walkPath σ idx y ty path = some (q, el)

private theorem extend_walks (laws : StateLaws σ) (H : ReturnShapes w y s (i :: q))
    (old : σ.typed w ty = true) (new : σ.typed y ty = true) (step : SStep)
    (part : ∀ a : Owned, a.tag? = s.bind Owned.tag? →
      ((Writes.stepAt idx step).bind fun o => ObservationStep.part σ a ty o) = some ([i], el))
    (next : ∀ a b, ReturnShapes a b (s.bind (·.at? [i])) q →
      σ.typed a el = true → σ.typed b el = true → WalksBoth σ idx el a b q) :
    WalksBoth σ idx ty w y (i :: q) := by
  obtain ⟨tw, ty', lw, ly⟩ := H.head (laws.parts_unmapped _ _ old).1
  obtain ⟨a, left, ta, first⟩ := single_step laws old lw (part w tw)
  obtain ⟨b, right, tb, last⟩ := single_step laws new ly (part y ty')
  obtain ⟨path, t, x, z⟩ := next a b (H.child left right) ta tb
  exact ⟨[step] ++ path, t, HeldReferences.walk_append [step] path w a ty el t [i] q first left x,
    HeldReferences.walk_append [step] path y b ty el t [i] q last right z⟩

theorem CutAt.walks {o : ObservationPath} {steps : List RowStep} {base : Path}
    {part : ObservedPart} (laws : StateLaws σ) (cut : CutAt σ ty o steps)
    (fields : ∀ i, RowStep.measure i ∉ steps)
    (mem : part ∈ observePath σ idx o base ty s false) (terminal : part.support = false)
    (shapes : ReturnShapes w y s (steps.map RowStep.part))
    (old : σ.typed w ty = true) (new : σ.typed y ty = true) :
    WalksBoth σ idx ty w y (steps.map RowStep.part) := by
  induction cut generalizing base s w y with
  | stop => exact ⟨[], _, rfl, rfl⟩
  | @field t f i el o steps atField _ ih =>
    rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
    split at mem
    · refine extend_walks (i := i) (q := steps.map RowStep.part) (el := el)
        laws shapes old new (.field f) ?_ ?_
      · intro a _
        simp [Writes.stepAt, ObservationStep.part, atField]
      · intro a b H ta tb
        exact ih (fun k h => fields k (List.mem_cons_of_mem _ h)) mem H ta tb
    · rw [List.mem_singleton] at mem
      subst part
      cases terminal
  | @payload t v f tag i el o steps atField _ ih =>
    rw [step_payload, List.mem_cons] at mem
    rcases mem with eq | mem
    · subst part
      cases terminal
    cases variants : σ.variants t with
    | none => simp [variants] at mem
    | some vs =>
      simp only [variants, atField] at mem
      split at mem
      · rename_i active
        refine extend_walks (i := i) (q := steps.map RowStep.part) (el := el)
          laws shapes old new (.payload v f) ?_ ?_
        · intro a tagEq
          simp only [Writes.stepAt, Option.bind_some, ObservationStep.part, variants, atField, tagEq, active, ite_true]
        · intro a b H ta tb
          exact ih (fun k h => fields k (List.mem_cons_of_mem _ h)) mem H ta tb
      · cases mem
  | measure => exact absurd List.mem_cons_self (fields _)

private theorem cons_same {i j : Nat} {a b : Path} (head : i = j) (tail : a = b) :
    i :: a = j :: b := by rw [head, tail]

/-- Every strict prefix stops before the measure, if any. Keep the
steps of this observation, even if another declaration covers the prefix. -/
theorem CutAt.shorter {o : ObservationPath} {steps : List RowStep}
    (cut : CutAt σ ty o steps) (pre : q <+: steps.map RowStep.part)
    (ne : q ≠ steps.map RowStep.part) :
    ∃ xs, CutAt σ ty o xs ∧ (∀ i, RowStep.measure i ∉ xs) ∧ xs.map RowStep.part = q := by
  induction cut generalizing q with
  | stop => exact absurd (List.prefix_nil.mp pre) ne
  | @field t f i el o steps field _ ih =>
    cases q with
    | nil => exact ⟨[], .stop, by simp, rfl⟩
    | cons j tail =>
      obtain ⟨head, rest⟩ := List.cons_prefix_cons.mp pre
      obtain ⟨xs, walk, clean, eq⟩ := ih rest (fun same => ne (cons_same head same))
      exact ⟨.field i :: xs, .field field walk, by simp [clean], cons_same head.symm eq⟩
  | @payload t v f tag i el o steps field _ ih =>
    cases q with
    | nil => exact ⟨[], .stop, by simp, rfl⟩
    | cons j tail =>
      obtain ⟨head, rest⟩ := List.cons_prefix_cons.mp pre
      obtain ⟨xs, walk, clean, eq⟩ := ih rest (fun same => ne (cons_same head same))
      exact ⟨.payload tag i :: xs, .payload field walk, by simp [clean], cons_same head.symm eq⟩
  | measure =>
    cases q with
    | nil => exact ⟨[], .stop, by simp, rfl⟩
    | cons j tail =>
      obtain ⟨head, rest⟩ := List.cons_prefix_cons.mp pre
      exact absurd (cons_same head (List.prefix_nil.mp rest)) ne

/-- The row's static field prefix supplies a typed replacement even
when the selected write goes deeper, for example into a window slot. -/
theorem returned_field_cut {steps : List RowStep} {o : ObservationPath} {part : ObservedPart}
    {row : List RowEntry} {e : RowEntry} {d : FormalReads} {r : String}
    {alive : String → Prop} {a b : Store} {z : Place} {keys : List Place}
    (laws : StateLaws σ) (value : ValueAt σ row alive a r d ty (.ref z keys) (some w))
    (mode : d.mode.isSome = false) (member : e ∈ row) (write : e.cat = .writes)
    (param : e.path.param = d.parameter) (cut : CutAt σ ty o steps)
    (fields : ∀ i, RowStep.measure i ∉ steps) (same : steps.map RowStep.part = e.path.below)
    (mem : part ∈ observePath σ idx o [] ty (ownedAt a z) false) (terminal : part.support = false)
    (there : ReferentThere σ b ty (.ref z keys))
    (actual : captureContents b (.ref z keys) = some y)
    (shapes : ReturnShapes w y (ownedAt a z) e.path.below) :
    TypedCut σ row d ty (.ref z keys) w b e.path.below := by
  have first := value.base (tracked_row member write param)
  rw [mode] at first
  obtain ⟨x, held, ok⟩ := there
  have eq := Option.some.inj (actual.symm.trans held)
  subst x
  have last : typedHeld σ (.owned y) ty = true := ok
  rw [← same] at shapes
  obtain ⟨path, el, left, right⟩ := cut.walks laws fields mem terminal shapes
    (first w rfl) (Bool.and_eq_true_iff.mp last).2
  rw [← same]
  exact (returned_cut_at laws value mode member write param same ⟨y, actual, last⟩ actual left right).1

/-- The steps are ones a written region of the parameter goes by, in the store of the
arrival, to a part that is no word read on the way. -/
def WrittenCut (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (r : String) (d : FormalReads) (z : Place)
    (steps : List RowStep) : Prop :=
  ∃ old ty, st.rootVer r = some old ∧ st.tyOf old = some ty ∧ ∃ region ∈ d.writes, ∃ part,
    CutAt σ ty (region.reached.region (frozenIndex st a.entry (a.inputs d) d)) steps ∧
    part ∈ observePath σ (fun x => frozenIndex st a.entry (a.inputs d) d (.name x))
      (region.reached.region (frozenIndex st a.entry (a.inputs d) d)) [] ty (ownedAt a.store z) false ∧
    part.support = false

/-- The remaining case is an actual difference below a declaration
naming a measure. The declaration is kept even in this case, with the
written region that goes by it. -/
theorem RowStart.field_or_measure {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {r old : String} {d : FormalReads} {z : Place} {keys : List Place}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
    {alive : String → Prop}
    (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some (.ref z keys))
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = false) (ver : contentValue (evalAll σ v st) old = some w)
    (value : ValueAt σ body.row alive a.store r d ty (.ref z keys) (some w))
    (there : ReferentThere σ b.store ty (.ref z keys))
    (actual : captureContents b.store (.ref z keys) = some y)
    (path : PathAt st info v a.store r q)
    (first : ∀ x, PathAt st info v a.store r x → x <+: q → x = q)
    (diff : w.at? q ≠ y.at? q) :
    (∃ cut, TypedCut σ body.row d ty (.ref z keys) w b.store cut ∧ cut <+: q) ∨
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.below <+: q ∧
      (∃ i, RowStep.measure i ∈ e.path.steps) ∧ WrittenCut σ st a r d z e.path.steps ∧
      ∀ other ∈ body.row, other.cat = .writes → other.path.param = d.parameter →
        other.path.below <+: e.path.below → other.path.below = e.path.below := by
  have rooted := call_rooted formed
  obtain ⟨c, capture, fixed⟩ := root_capture laws cover rooted ret.1 (mem_of_lookup _ root)
  have same := Option.some.inj ((fixed d formal).symm.trans cap)
  subst c
  have original := path
  obtain ⟨entry, listed, t, ps, one, places, eq, p, member, atPath⟩ := path
  have writes := (returned_of (u := v) rfl rfl rfl ret).attributed entry listed t ps one places p member
  rw [eq] at writes
  obtain ⟨region, inRow, _, part, mem, terminal, target, physical, above⟩ :=
    attributed_selection formal cap root type writes
  obtain ⟨e, he, write, param, cut⟩ :=
    (S.rows laws selected cover rooted).2 r d old ty _ formal root type cap region inRow
  let eval := frozenIndex st a.entry (a.inputs d) d
  let offset := fun x => eval (.name x)
  have staticCut : CutAt σ ty (region.reached.region eval) e.path.steps := cut
  have observed : part ∈ observePath σ offset (region.reached.region eval) [] ty (ownedAt a.store z) false := mem
  rw [physical_placeOf] at physical
  have pre : e.path.below <+: part.path := staticCut.under observed terminal
  have prefixPath := pre.trans (placeOf_order capture.apart physical (capture.path entry.1 p q atPath) above)
  by_cases measured : ∃ i, RowStep.measure i ∈ e.path.steps
  · by_cases isolated : ∀ other ∈ body.row, other.cat = .writes → other.path.param = d.parameter →
        other.path.below <+: e.path.below → other.path.below = e.path.below
    · exact Or.inr ⟨e, he, write, param, prefixPath, measured,
        ⟨old, ty, root, type, region, inRow, part, staticCut, observed, terminal⟩, isolated⟩
    simp only [Classical.not_forall] at isolated
    obtain ⟨other, ho, writesOther, sameRoot, preOther, ne⟩ := isolated
    obtain ⟨xs, walk, clean, same⟩ := staticCut.shorter preOther ne
    have sub := preOther.trans prefixPath
    have shorter := return_shapes laws formed cover ret capture
      (Option.bind_eq_some_iff.mpr ⟨old, root, ver⟩) actual original first sub diff
    exact Or.inl ⟨_, returned_field_cut laws value mode ho writesOther sameRoot walk
      clean same observed terminal there actual shorter, sub⟩
  have shorter := return_shapes laws formed cover ret capture
    (Option.bind_eq_some_iff.mpr ⟨old, root, ver⟩) actual original first prefixPath diff
  exact Or.inl ⟨_, returned_field_cut laws value mode he write param staticCut
    (fun i hi => measured ⟨i, hi⟩) rfl observed terminal there actual shorter, prefixPath⟩

end Kernel.ReferentVersions
