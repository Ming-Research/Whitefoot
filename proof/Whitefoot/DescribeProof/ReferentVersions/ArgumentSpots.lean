module

public import Whitefoot.DescribeProof.HeldReferences.Spots
public import Whitefoot.DescribeProof.ReferentVersions.TagWays
public import Whitefoot.DescribeProof.ReferentVersions.TargetLocated
public import Whitefoot.DescribeProof.ReferentVersions.WrittenSpots
public import Whitefoot.DescribeProof.WaysKept.Written

/-!
# A written argument's place in what a parameter refers to (#2263)

A call that writes through a reference into what a parameter of the caller
refers to writes at or below a place the argument holds. Steps of types lead to
that place from one the parameter was given (`argument_spot`): the argument's
location names them in the parameter's version (`named_way`), and a write's place
has values of one shape above it in the version and in the store (`writesAlike`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderPlaces StateProof.CallWrites StateProof.Writes
open DescribeProof.ReferencesSelect (leads_congr)

variable {σ : StateSetting}

theorem alike_shapes {w s : Owned} {q r : Path} (h : writesAlike w s q = true) (pre : r <+: q) (ne : r ≠ q) :
    shapeAt (some w) r = shapeAt (some s) r := by
  unfold writesAlike at h
  have lt : r.length < q.length := by
    rcases Nat.lt_or_ge r.length q.length with lt | ge
    · exact lt
    · exact absurd (pre.eq_of_length_le ge) ne
  have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 r.length (List.mem_range.2 lt)
  rw [← List.prefix_iff_eq_take.1 pre] at one
  exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 one).1

theorem tagsOf_shape (o : Option Owned) (r : Path) :
    tagsOf o r = (shapeAt o r).bind fun s => s.map fun t => t.2.1 := by
  unfold tagsOf shapeAt
  cases o.bind fun x => x.at? r with
  | none => rfl
  | some a => cases a <;> rfl

theorem placed_path {src : RangeSource} {l : HeaderLoc} {base : Option Place} {parent : Option Held} {ty : σ.Ty}
    {w : Owned} {at_ : Option σ.Ty} {p : Place} (h : src.placed σ l base parent (some ty) (some w) at_ p = true) :
    ∃ q tp, src.versionPath base parent p = some q ∧ at_ = some tp ∧
      l.names σ src.projection.isSome w ty tp q = true := by
  unfold RangeSource.placed at h
  cases path : src.versionPath base parent p with
  | none =>
    rw [path] at h
    cases h
  | some q =>
    rw [path] at h
    cases at_ with
    | none => cases h
    | some tp => exact ⟨q, tp, rfl, rfl, h⟩

/-- Each place a written argument holds is one its location names, at the type the
argument gives it. -/
theorem held_named {src : RangeSource} {base : Option Place} {parent : Option Held} {arg : Held} {refTy : Option σ.Ty}
    {rty ty : σ.Ty} {w : Owned} (within : src.within σ base parent (some arg) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false) (refers : refTy.bind σ.referent = some rty) {y : Place} (hy : y ∈ heldPlaces arg) :
    ∃ (tp : σ.Ty) (l : HeaderLoc) (q : Path), (y, tp) ∈ arg.typedPlaces rty ∧ src.versionPath base parent y = some q ∧
      l.names σ src.projection.isSome w ty tp q = true := by
  unfold RangeSource.within at within
  rw [some_, Bool.false_or, Option.any_some] at within
  cases arg with
  | owned => cases hy
  | ref p ks =>
    obtain ⟨one, _⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 within y hy)
    obtain ⟨l, _, one⟩ := List.any_eq_true.1 one
    obtain ⟨q, tp, path, at_, names⟩ := placed_path (Bool.and_eq_true_iff.1 one).2
    obtain rfl : rty = tp := Option.some.inj (refers.symm.trans at_)
    obtain rfl : y = p := List.mem_singleton.1 (show y ∈ [p] from hy)
    exact ⟨rty, l, q, List.mem_cons_self, path, names⟩
  | range b es ks =>
    obtain ⟨one, _⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 within y hy)
    obtain ⟨l, _, one⟩ := List.any_eq_true.1 one
    obtain ⟨q, tp, path, at_, names⟩ := placed_path (Bool.and_eq_true_iff.1 one).2
    obtain ⟨rty', at', elem⟩ := Option.bind_eq_some_iff.1 (show (refTy.bind σ.referent).bind σ.element = some tp from at_)
    obtain rfl : rty = rty' := Option.some.inj (refers.symm.trans at')
    exact ⟨tp, l, q, range_spot elem hy, path, names⟩

theorem typed_once {h : Held} {ty t t' : σ.Ty} {x : Place} (one : (x, t) ∈ h.typedPlaces ty)
    (two : (x, t') ∈ h.typedPlaces ty) : t = t' := by
  cases h with
  | owned => cases one
  | ref =>
    cases List.mem_singleton.1 one
    cases List.mem_singleton.1 two
    rfl
  | range =>
    obtain ⟨el, isEl, inside⟩ := List.mem_flatMap.1 one
    obtain ⟨el', isEl', inside'⟩ := List.mem_flatMap.1 two
    obtain ⟨_, _, eq⟩ := List.mem_map.1 inside
    obtain ⟨_, _, eq'⟩ := List.mem_map.1 inside'
    have same : el = el' :=
      Option.some.inj ((Option.mem_toList.1 isEl).symm.trans (Option.mem_toList.1 isEl'))
    exact (congrArg Prod.snd eq).symm.trans (same.trans (congrArg Prod.snd eq'))

/-- Steps lead to each place of a written argument above a write of it, from a place of
what the parameter was given. -/
theorem argument_spot (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation} (wf : WF st)
    (parented : Parented st) (rooted : st.formalsRooted = true) (cover : CoversUnder σ st a v) {ref ver : String}
    {row : RowRegion} {t : RefTarget} (ht : t ∈ st.targetsOf st.nodes.length ref) {ps : List Place}
    (places : rowPlaces σ st v a.store ref t row = some ps) {x : Place} (mem : x ∈ ps) {d : FormalReads}
    (formal : st.formal? t.root = some d) (root : st.rootVer t.root = some ver) {ty rty : σ.Ty} (type : st.tyOf ver = some ty)
    {c arg : Held} (cap : a.capture d = some c) (held : contentIn (evalAll σ v st) (st.canon ref) = some arg)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) {y : Place} {tp : σ.Ty}
    (listed : (y, tp) ∈ arg.typedPlaces rty) (over : y.covers x = true) :
    ∃ u tu, (u, tu) ∈ c.typedPlaces ty ∧ LedFrom σ a.store u tu y tp := by
  have within : (st.writeSource (st.locationsOf t) t.root ref).within σ (v.place t.root)
      ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) (contentIn (evalAll σ v st) (st.canon ref))
      (st.tyOf (st.canon ref)) (st.tyOf ver) (contentValue (evalAll σ v st) ver) = true :=
    heldWithin_at (rowPlaces_within places) root
  obtain ⟨arg', rty', w, stored, target, held', refers', value, storedAt, _, _, paths⟩ := rowPlaces_spec places
  obtain rfl : arg = arg' := Option.some.inj (held.symm.trans held')
  obtain rfl : rty = rty' := Option.some.inj (refers.symm.trans refers')
  obtain ⟨qx, pathX, alike⟩ := paths x mem
  rw [root, Option.bind_some] at value
  rw [held', type, value] at within
  obtain ⟨tp', l, qy, listed', pathY, names⟩ := held_named within (write_located wf parented ht) refers (typed_held listed)
  obtain rfl := typed_once listed listed'
  have pathY : pathOf st v t.root ref y = some qy := pathY
  -- What the parameter holds, and how the state reads it.
  have inRoots := mem_of_lookup _ root
  obtain ⟨c', K, same⟩ := root_capture laws cover rooted (a' := a) ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩ inRoots
  obtain rfl : c = c' := Option.some.inj (cap.symm.trans (same d formal))
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (t.root, ver) inRoots
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c', ty', F⟩ := Iterations.formalParts_of laws agree
  obtain rfl : c = c' := Option.some.inj (cap.symm.trans (formal_frame cover rooted inRoots formal F).1)
  obtain rfl : ty = ty' := Option.some.inj (type.symm.trans F.verTy)
  have projection := projection_of_formal formal
  have typed := F.held
  have apart : ApartIn ((st.projectionOf t.root).bind (contentIn (evalAll σ v st))) := by
    intro b es ks eq
    cases mode : d.mode with
    | none =>
      rw [projection, mode] at eq
      cases eq
    | some m =>
      rw [projection, mode] at eq
      exact K.apart b es ks (Option.some.inj (F.capture.symm.trans eq))
  -- The version and the store have the same tags on the way to `y`.
  obtain ⟨tail, split⟩ := covers_split over
  have further : qx = qy ++ tail := by
    have below := versionPath_append apart pathY tail
    rw [← split] at below
    exact Option.some.inj (pathX.symm.trans below)
  have tags : ∀ r, r <+: qy → r ≠ qy → ∀ z, placeOf c r = some z → tagAt a.store z = tagsOf (some w) r := by
    intro r pre ne z at_
    have ne' : r ≠ qx := by
      intro eq
      have le := pre.length_le
      rw [eq, further, List.length_append] at le
      have nil : tail = [] := List.length_eq_zero_iff.1 (by omega)
      rw [nil, List.append_nil] at further
      exact ne (eq.trans further)
    have shapes := alike_shapes alike (pre.trans ⟨tail, further.symm⟩) ne'
    rw [tagsOf_shape, shapes, ← tagsOf_shape]
    have content := content_placeOf a.store at_
    rw [K.stored ref a.store stored storedAt] at content
    unfold tagAt
    rw [← content]
    rfl
  obtain ⟨P, steps⟩ := named_way laws names
  have atY := K.path ref y qy pathY
  cases mode : d.mode with
  | none =>
    rw [mode] at typed projection
    have flat : (st.projectionOf t.root).isSome = false := by
      rw [projection]
      rfl
    have way := steps_lead steps flat rfl
    cases c with
    | owned => cases atY
    | range => simp [captureTyped] at typed
    | ref b ks =>
      refine ⟨b, ty, List.mem_cons_self, qy, (Option.some.inj atY).symm,
        leads_congr way fun r pre ne => ?_⟩
      exact tags r pre ne _ rfl
  | some m =>
    rw [mode] at typed projection
    cases c with
    | owned => cases atY
    | ref => simp [captureTyped] at typed
    | range b es ks =>
      have run : (σ.element ty).isSome = true := by
        simp only [captureTyped, Bool.and_eq_true] at typed
        obtain ⟨el, elem, _⟩ := (Option.any_eq_true _ _).1 typed.2
        rw [elem]
        rfl
      have flag : (st.projectionOf t.root).isSome = true := by
        rw [projection]
        rfl
      have steps : TagSteps σ (st.projectionOf t.root).isSome ty P (tagsTo (some w) qy) tp := steps
      rw [flag] at steps
      rcases steps_projected laws steps run with ⟨nil, _⟩ | ⟨k, r, el, eq, elem, way⟩
      · rw [nil] at atY
        cases atY
      · subst eq
        obtain ⟨e, he, isY⟩ := Option.map_eq_some_iff.1
          (show es[k]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some y from atY)
        refine ⟨e, el, range_spot elem (List.mem_of_getElem? he), r, isY.symm,
          leads_congr way fun r' pre ne => ?_⟩
        refine (tags (k :: r') ?_ (fun eq => ne (List.cons.inj eq).2) (e.below r') ?_).trans
          (congrFun (tagsOf_below (some w) [k]) r')
        · exact (List.prefix_append_right_inj [k]).2 pre
        · show es[k]?.map (fun p => (⟨p.root, p.path ++ r'⟩ : Place)) = _
          rw [he]
          rfl

end Kernel.ReferentVersions
