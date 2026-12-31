module

public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
public import Whitefoot.DescribeProof.ReferentVersions.Cuts
public import Whitefoot.DescribeProof.Returns.OrdinaryWrites
public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.ReferentVersions.Stored

/-! # The comparison at a write before a call (#2258, #2315) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof.CallWrites

section StaticPath

open StateProof StateProof.Writes

variable {σ : StateSetting} {a b : Option Owned} {path : Path}

def MatchCut (a b : Option Owned) (path : Path) : Prop :=
  (∀ y : Path, y <+: path → shapeAt a y = shapeAt b y) ∧
  a.bind (·.at? path) = b.bind (·.at? path)

theorem MatchCut.head (same : MatchCut a b path) :
    a.isSome = b.isSome ∧ a.bind Owned.tag? = b.bind Owned.tag? := by
  have eq := same.1 [] List.nil_prefix
  cases a <;> cases b <;> simp [shapeAt, Owned.at?] at eq ⊢
  exact (shape_parts eq).1

theorem MatchCut.child {i : Nat} (same : MatchCut a b (i :: path)) :
    MatchCut (a.bind (·.at? [i])) (b.bind (·.at? [i])) path := by
  constructor
  · intro y pre
    have eq := same.1 ([i] ++ y) (by
      obtain ⟨tail, rfl⟩ := pre
      exact ⟨tail, rfl⟩)
    unfold shapeAt at eq
    rw [at_append, at_append b] at eq
    exact eq
  · rw [← at_append, ← at_append b]
    exact same.2

def destinations (h : Held) (parts : List ObservedPart) : Option (List Place) := do
  guard (parts.all fun part => part.typed && part.backed)
  (parts.filter fun p => !p.support).mapM (physicalObservation h)

private theorem skip_layout (h : Held) (base : Path) (ty : σ.Ty) (w : Owned)
    (q : LayoutQuery) (rest : List ObservedPart) :
    destinations h (layoutWords σ false base ty (some w) q ++ rest) = destinations h rest := by
  have valid : (layoutWords σ false base ty (some w) q).all (fun x => x.typed && x.backed) = true := by
    apply List.all_eq_true.mpr
    intro x mem
    rw [layoutWords_list] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  have empty : (layoutWords σ false base ty (some w) q).filter (fun x => !x.support) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x mem
    simp [(layoutWords_marks base ty w q x mem).2]
  unfold destinations
  rw [List.all_append, valid, Bool.true_and, List.filter_append, empty, List.nil_append]

private theorem static_destinations (laws : StateLaws σ) {ty : σ.Ty} {o : ObservationPath}
    {steps : List RowStep} (cut : CutAt σ ty o steps)
    (same : MatchCut a b (steps.map RowStep.part)) (idx : String → Option Int)
    (base : Path) (p : Place) (ks : List Place) :
    destinations (.ref p ks) (observePath σ idx o base ty a false) =
      destinations (.ref p ks) (observePath σ idx o base ty b false) := by
  induction cut generalizing a b base with
  | stop =>
    have eq := same.2
    have ab : a = b := by
      cases a <;> cases b <;> simp [Owned.at?] at eq ⊢
      exact eq
    rw [ab]
  | field atField _ ih =>
    rw [step_field idx _ _ _ _ _ _ _ _ atField, step_field idx _ _ _ _ _ _ _ _ atField,
      same.head.1]
    split
    · exact ih same.child _
    · rfl
  | @payload t v _ _ _ _ _ _ atField _ ih =>
    rw [step_payload, step_payload, same.head.2]
    cases variants : σ.variants t with
    | none => rfl
    | some vs =>
      simp only [atField]
      split
      · exact ih same.child _
      · rfl
  | @measure t m _ _ _ =>
    have present := same.head.1
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some => cases present
    | some x =>
      cases b with
      | none => cases present
      | some y =>
        rw [observe_measure, observe_measure, skip_layout, skip_layout, laws.measure_path t m x y]
        cases σ.measurePath t y m <;> rfl

/-- A static cut suffices to compare destinations. In particular a measure
may list support words beside its address, outside the caller's write. -/
theorem CutAt.places (laws : StateLaws σ) {ty : σ.Ty} {row : RowRegion}
    {idx : String → Option Int} {steps : List RowStep}
    (cut : CutAt σ ty (row.region fun t => match t with | .name x => idx x | _ => none) steps)
    (shapes : ∀ y : Path, y <+: steps.map RowStep.part → shapeAt a y = shapeAt b y)
    (contents : a.bind (·.at? (steps.map RowStep.part)) = b.bind (·.at? (steps.map RowStep.part)))
    (p : Place) (ks : List Place) :
    row.places σ idx ty (.ref p ks) a = row.places σ idx ty (.ref p ks) b :=
  static_destinations laws cut (a := a) (b := b) ⟨shapes, contents⟩ idx [] p ks

end StaticPath

/-- Recover the cut in version coordinates from physical containment.
For a range, separation identifies the ordinal in the original capture. -/
theorem BelowCut.of_under_entry {row : List RowEntry} {e : RowEntry} {d : FormalReads}
    {saved : Store} {act : ActId} {h : Held} {q : Path} {p : Place}
    (mem : e ∈ row) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (entry : saved.root? (.binding act (entryName d.parameter)) = some h)
    (apart : Kernel.StateProof.CallWrites.Apart h) (placed : placeOf h q = some p) (under : UnderEntry saved act e p) :
    BelowCut row d h p q := by
  exact BelowCut.of_under mem write param entry under apart placed

/-- Use the enclosing write entry at its original capture. The store is
the caller's at the argument valuation, before the call takes effect. -/
theorem ValueAt.before_call {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
    {s : Store} {root : String} {d : FormalReads} {ty : σ.Ty} {h : Held} {v : Option Owned}
    {p : Place} {part : ObservedPart} (value : ValueAt σ row alive s root d ty h v)
    (under : BelowCut row d h p part.path) :
    v.bind (·.at? part.path) = ownedAt s p ∧
    (∀ y : Path, y <+: part.path → shapeAt v y = shapeAt (captureContents s h) y) ∧
    Alike v (captureContents s h) part := by
  refine ⟨under.window value.agrees, ?_⟩
  obtain ⟨e, mem, cat, param, cut, z, tail, path, eq, _⟩ := under
  have pre : cut <+: part.path := by rw [eq]; exact List.prefix_append _ _
  have same := value.compared e mem cat param
  exact ⟨same.values.shapes path (same.above _ _ path) pre, same.alike path pre⟩

/-- A tag can be observed above the write. Comparing its shape does
not require the contents of sibling fields to agree. -/
def ObservationCut (row : List RowEntry) (d : FormalReads) (h : Held)
    (p : Place) (r : Path) (part : ObservedPart) : Prop :=
  BelowCut row d h (p.below part.path) (r ++ part.path) ∨
    part.prefixOnly = true ∧ part.lookup = none ∧
    ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      ∃ cut z, CutPath e h cut z ∧ r ++ part.path <+: cut

theorem ValueAt.observation_shapes {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
    {s : Store} {root : String} {d : FormalReads} {ty : σ.Ty} {h : Held} {v : Option Owned}
    {p : Place} {r : Path} {part : ObservedPart} (value : ValueAt σ row alive s root d ty h v)
    (obs : ObservationCut row d h p r part) :
    ∀ y : Path, y <+: r ++ part.path → shapeAt v y = shapeAt (captureContents s h) y := by
  rcases obs with below | ⟨_, _, e, mem, cat, param, cut, z, path, pre⟩
  · exact (value.before_call (part := { part with path := r ++ part.path }) below).2.1
  have same := value.compared e mem cat param
  intro y sub
  exact same.values.shapes path (same.above _ _ path) (List.prefix_refl cut) y (sub.trans pre)

/-- A reference into a caller version can select its writes locally.
Use root coordinates only for containment. Even if no place is selected,
the first observation supplies the shape at the argument. -/
theorem ValueAt.ref_places {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
    {s : Store} {root : String} {d : FormalReads} {ty arg : σ.Ty} {h : Held} {v : Option Owned}
    {p : Place} {ks : List Place} {r : Path} {actual : Owned} {ps : List Place}
    (value : ValueAt σ row alive s root d ty h v) (laws : StateLaws σ)
    (base : placeOf h r = some p) (here : ownedAt s p = some actual)
    (typed : captureTyped σ arg none s p (.ref p ks) = true)
    (write : RowRegion) (idx : String → Option Int)
    (physical : write.places σ idx arg (.ref p ks) (some actual) = some ps)
    (under : ∀ part ∈ write.parts σ idx arg (some actual) false,
      ObservationCut row d h p r part) :
    ∃ target, v.bind (·.at? r) = some target ∧
      write.places σ idx arg (.ref p ks) (some target) = some ps := by
  have stored := (content_placeOf s base).trans here
  have shapes : ∀ part ∈ write.parts σ idx arg (some actual) false,
      ∀ y : Path, y <+: part.path →
        shapeAt (v.bind (·.at? r)) y = shapeAt (some actual) y := by
    intro part mem y pre
    have same := value.observation_shapes (under part mem) (r ++ y) (by
        obtain ⟨tail, eq⟩ := pre
        exact ⟨tail, by simp only [eq, List.append_assoc]⟩)
    unfold shapeAt at same
    rw [at_append, at_append (captureContents s h), stored] at same
    exact same
  have present : (v.bind (·.at? r)).isSome = true := by
    obtain ⟨part, rest, parts, _⟩ := StateProof.observe_first idx
      (write.region fun t => match t with | .name x => idx x | _ => none) [] arg (some actual)
    have first : write.parts σ idx arg (some actual) false = part :: rest := parts
    have same := shapes part (by rw [first]; exact List.mem_cons_self) [] List.nil_prefix
    cases eq : v.bind (·.at? r) with
    | some => rfl
    | none => simp [eq, shapeAt, Owned.at?] at same
  obtain ⟨target, selected⟩ := Option.isSome_iff_exists.mp present
  refine ⟨target, selected, DescribeProof.Returns.places_of_alike laws typed write idx physical
    (fun _ _ _ eq => by cases eq) ?_⟩
  intro part mem _ _
  have layout := shapes part mem
  rw [selected] at layout
  refine ⟨fun y pre _ => (layout y pre).symm, ?_⟩
  rcases under part mem with cut | ⟨onlyShape, noLookup, _⟩
  · have same := cut.window value.agrees
    have loc : placeOf h (r ++ part.path) = some (p.below part.path) := placeOf_append base part.path
    rw [at_append, selected, ← content_placeOf s loc,
      at_append (captureContents s h), stored] at same
    exact ⟨fun _ _ => same.symm, fun i _ _ => congrArg (fun x => lengthAdmits x i) same.symm⟩
  · constructor
    · intro _ full
      rw [onlyShape] at full
      cases full
    · intro i b lookup
      rw [noLookup] at lookup
      cases lookup

/-- Continue a covered element in the physical and version paths together. -/
theorem BelowCut.append {row : List RowEntry} {d : FormalReads} {h : Held} {p : Place} {r : Path}
    (cut : BelowCut row d h p r) (tail : Path) :
    BelowCut row d h (p.below tail) (r ++ tail) := by
  obtain ⟨e, mem, cat, param, q, z, rest, path, rfl, rfl⟩ := cut
  exact ⟨e, mem, cat, param, q, z, rest ++ tail, path, List.append_assoc _ _ _,
    by simp [Place.below, List.append_assoc]⟩

/-- A covered static prefix suffices even if a descriptor beside it
is outside the caller's write. Alternatively compare each observation. -/
def RefCuts {σ : StateSetting} (row : List RowEntry) (d : FormalReads) (h : Held)
    (p : Place) (r : Path) (arg : σ.Ty) (actual : Owned) (write : RowRegion)
    (idx : String → Option Int) : Prop :=
  (∃ steps, CutAt σ arg (write.region fun t => match t with | .name x => idx x | _ => none) steps ∧
    BelowCut row d h (p.below (steps.map RowStep.part)) (r ++ steps.map RowStep.part)) ∨
  ∀ part ∈ write.parts σ idx arg (some actual) false, ObservationCut row d h p r part

theorem ValueAt.ref_comparison {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
    {s : Store} {root : String} {d : FormalReads} {ty arg : σ.Ty} {h : Held} {v : Option Owned}
    {p : Place} {ks : List Place} {r : Path} {actual : Owned} {ps : List Place}
    (value : ValueAt σ row alive s root d ty h v) (laws : StateLaws σ)
    (base : placeOf h r = some p) (here : ownedAt s p = some actual)
    (typed : captureTyped σ arg none s p (.ref p ks) = true)
    (write : RowRegion) (idx : String → Option Int)
    (physical : write.places σ idx arg (.ref p ks) (some actual) = some ps)
    (cuts : RefCuts (σ := σ) row d h p r arg actual write idx) :
    (∃ target, v.bind (·.at? r) = some target ∧
      write.places σ idx arg (.ref p ks) (some target) = some ps) ∧
    (∀ y : Path, y <+: r → shapeAt v y = shapeAt (captureContents s h) y) ∧
    ∀ part ∈ write.parts σ idx arg (some actual) false, part.support = false →
      ObservationCut row d h p r part := by
  rcases cuts with ⟨steps, cut, under⟩ | all
  · let q := steps.map RowStep.part
    have shapes : ∀ y : Path, y <+: r ++ q → shapeAt v y = shapeAt (captureContents s h) y :=
      (value.before_call (part := { path := r ++ q }) under).2.1
    have stored := (content_placeOf s base).trans here
    have localShapes : ∀ y : Path, y <+: q →
        shapeAt (v.bind (·.at? r)) y = shapeAt (some actual) y := by
      intro y pre
      have eq := shapes (r ++ y) (by
        obtain ⟨tail, eq⟩ := pre
        exact ⟨tail, by simp only [eq, List.append_assoc]⟩)
      unfold shapeAt at eq
      rw [at_append, at_append (captureContents s h), stored] at eq
      exact eq
    have contents := under.window value.agrees
    have loc : placeOf h (r ++ q) = some (p.below q) := placeOf_append base q
    rw [← content_placeOf s loc, at_append, at_append (captureContents s h), stored] at contents
    have equal := CutAt.places (row := write) (idx := idx) laws cut localShapes contents p ks
    refine ⟨?_, fun y pre => shapes y (pre.trans (List.prefix_append _ _)), ?_⟩
    · cases selected : v.bind (·.at? r) with
      | none =>
        have eq := localShapes [] List.nil_prefix
        simp [selected, shapeAt, Owned.at?] at eq
      | some target =>
        rw [selected] at equal
        exact ⟨target, rfl, equal.trans physical⟩
    · intro part mem terminal
      have pre : q <+: part.path := cut.under (base := []) (idx := idx) (w := some actual) mem terminal
      obtain ⟨tail, eq⟩ := pre
      left
      rw [← eq]
      simpa only [Place.below, List.append_assoc] using under.append tail
  · obtain ⟨part, rest, parts, _⟩ := StateProof.observe_first idx
      (write.region fun t => match t with | .name x => idx x | _ => none) [] arg (some actual)
    have first : write.parts σ idx arg (some actual) false = part :: rest := parts
    have layout := value.observation_shapes (all part (by rw [first]; exact List.mem_cons_self))
    exact ⟨value.ref_places laws base here typed write idx physical all,
      fun y pre => layout y (pre.trans (List.prefix_append _ _)), fun x mem _ => all x mem⟩

/-- Lift the physical write through the argument path and compare
every ancestor in coordinates of the original caller capture. -/
theorem ValueAt.ref_destinations {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
    {s : Store} {root : String} {d : FormalReads} {ty arg : σ.Ty} {h : Held} {v : Option Owned}
    {p : Place} {ks : List Place} {r : Path} {actual stored : Owned} {ps : List Place}
    (value : ValueAt σ row alive s root d ty h v)
    (base : placeOf h r = some p) (here : ownedAt s p = some actual)
    (contents : captureContents s h = some stored) (clear : stored.unmapped r = true)
    (write : RowRegion) (idx : String → Option Int)
    (physical : write.places σ idx arg (.ref p ks) (some actual) = some ps)
    (below : ∀ z ∈ ps, ∃ tail, z = p.below tail ∧ StateProof.CallWrites.Takes actual actual tail)
    (under : ∀ part ∈ write.parts σ idx arg (some actual) false,
      part.support = false → ObservationCut row d h p r part) :
    ∀ z ∈ ps, ∃ tail, z = p.below tail ∧ StateProof.CallWrites.Takes stored stored (r ++ tail) ∧
      ∀ y : Path, y <+: r ++ tail → shapeAt v y = shapeAt (some stored) y := by
  have atArg := (content_placeOf s base).trans here
  rw [contents, Option.bind_some] at atArg
  have above := DescribeProof.Returns.shapes_of_unmapped atArg clear
  unfold RowRegion.places at physical
  dsimp only at physical
  obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp physical
  intro z mem
  obtain ⟨part, kept, placed⟩ := StateProof.Extend.mapM_mem _ mapped z mem
  obtain ⟨tail, eq, takes⟩ := below z mem
  have same : part.path = tail := List.append_cancel_left
    (show p.path ++ part.path = p.path ++ tail from
      congrArg Place.path ((show p.below part.path = z from Option.some.inj placed).trans eq))
  subst tail
  refine ⟨part.path, eq, DescribeProof.Returns.takes_through atArg above takes, ?_⟩
  rw [← contents]
  obtain ⟨memPart, terminal⟩ := List.mem_filter.mp kept
  exact value.observation_shapes (under part memPart (by simpa using terminal))

open StateProof

/-- Recover version coordinates from the original capture, including
the slot ordinal when the formal denotes a range. -/
private theorem formal_coordinates {σ : StateSetting} {st : State σ} {u : SValuation}
    {s : Store} {root : String} {d : FormalReads} {ty : σ.Ty} {h : Held} {b : Place}
    (formal : st.formal? root = some d) (loc : u.place root = some b)
    (cap : contentIn (evalAll σ u st) d.capture = some h)
    {entry : Store} (typed : captureTyped σ ty d.mode entry b h = true) (ref : String) :
    (st.rangeSource root ref).stored (u.place root)
      ((st.projectionOf root).bind (contentIn (evalAll σ u st))) s = captureContents s h ∧
    ∀ q z, placeOf h q = some z → pathOf st u root ref z = some q := by
  have proj := projection_of_formal formal
  cases mode : d.mode with
  | none =>
    rw [mode] at proj typed
    change st.projectionOf root = none at proj
    cases h with
    | owned => cases typed
    | range => simp [captureTyped] at typed
    | ref p ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      have eq : b = p := typed.1.2
      subst p
      have plain : (st.rangeSource root ref).projection = none := proj
      constructor
      · simp only [RangeSource.stored, plain, loc, Option.bind_some, captureContents]
      intro q z placed
      have eq : b.below q = z := Option.some.inj placed
      subst z
      rw [pathOf, loc]
      exact versionPath_plain plain _ _ _
  | some m =>
    rw [mode] at proj typed
    change st.projectionOf root = some d.capture at proj
    cases h with
    | owned => cases typed
    | ref => simp [captureTyped] at typed
    | range base es ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      have apart : placesApart es = true := typed.1.1.2
      have projected : (st.rangeSource root ref).projection = some d.capture := proj
      constructor
      · simp only [RangeSource.stored, projected, proj, Option.bind_some, cap, captureContents]
      intro q z placed
      cases q with
      | nil => cases placed
      | cons i tail =>
        obtain ⟨p, slot, rfl⟩ := Option.map_eq_some_iff.mp
          (show es[i]?.map (fun x => x.below tail) = some z from placed)
        rw [pathOf, proj, Option.bind_some, cap]
        have sep : HeaderPlaces.ApartIn (some (.range base es ks)) := by
          intro b' es' ks' eq
          cases eq
          exact apart
        exact HeaderPlaces.versionPath_append sep
          (versionPath_projected projected (u.place root) apart slot) tail

/-- A named version path that reaches a value has only aggregate
ancestors. Their shapes exclude keyed ancestors in physical storage. -/
theorem unmapped_of_within {σ : StateSetting} {st : State σ} {u : SValuation}
    {t : RefTarget} {ref ver : String} {w stored target : Owned} {h : Held} {p : Place} {r : Path}
    (held : contentIn (evalAll σ u st) (st.rangeSource t.root ref).ref = some h)
    (member : p ∈ heldPlaces h) (locs : (st.writeSource (st.locationsOf t) t.root ref).locs ≠ [])
    (within : heldWithin σ st u t ref = true) (root : st.rootVer t.root = some ver)
    (version : contentValue (evalAll σ u st) ver = some w)
    (path : pathOf st u t.root ref p = some r) (part : w.at? r = some target)
    (shapes : ∀ y : Path, y <+: r → shapeAt (some w) y = shapeAt (some stored) y) :
    stored.unmapped r = true := by
  let src := st.writeSource (st.locationsOf t) t.root ref
  change contentIn (evalAll σ u st) src.ref = _ at held
  dsimp only [heldWithin] at within
  replace within := (Bool.and_eq_true_iff.mp within).2
  rw [root, Option.any_some, version] at within
  change src.within σ (u.place t.root) _ (contentIn (evalAll σ u st) src.ref) _ _ (some w) = true at within
  rw [held] at within
  have clear := DescribeProof.Returns.within_unmapped (src := src) (r := r) locs member path within
  have above := DescribeProof.Returns.shapes_of_unmapped part clear
  apply unmapped_iff.mpr
  intro y tail eq ne m keyed
  have pre : y <+: r := ⟨tail, eq.symm⟩
  have strict : y ≠ r := by
    intro same
    rw [← same] at eq
    have len := congrArg List.length eq
    simp at len
    exact ne len
  have agg := above y pre strict
  rw [shapes y pre, shapeAt_some, keyed] at agg
  cases agg

/-- A reference passed from a formal may select a proper subobject.
The root version is only compared at the observations of this write. -/
theorem ValueAt.ref_write_parts {σ : StateSetting} {st : State σ} {u : SValuation}
    {row : List RowEntry} {alive : String → Prop} {s : Store} {d : FormalReads}
    {ty arg : σ.Ty} {h : Held} {b p : Place} {ks ps : List Place} {r : Path}
    {actual stored : Owned} {x : String × RowRegion} {t : RefTarget} {ver : String}
    (value : ValueAt σ row alive s t.root d ty h (contentValue (evalAll σ u st) ver))
    (laws : StateLaws σ) (formal : st.formal? t.root = some d)
    (root : st.rootVer t.root = some ver) (loc : u.place t.root = some b)
    (cap : contentIn (evalAll σ u st) d.capture = some h)
    {entry : Store} (typed : captureTyped σ ty d.mode entry b h = true)
    (base : placeOf h r = some p) (here : ownedAt s p = some actual)
    (contents : captureContents s h = some stored)
    (held : contentIn (evalAll σ u st) (st.rangeSource t.root x.1).ref = some (.ref p ks))
    (locs : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (argTyped : captureTyped σ arg none s p (.ref p ks) = true)
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st u t x.1 = true)
    (below : ∀ z ∈ ps, ∃ tail, z = p.below tail ∧ StateProof.CallWrites.Takes actual actual tail) :
    let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ u st) z)).lookup y).join
    x.2.places σ idx arg (.ref p ks) (some actual) = some ps →
    RefCuts (σ := σ) row d h p r arg actual x.2 idx →
    DescribeProof.Returns.WriteParts st u s x t (.ref p ks) arg actual := by
  intro idx physical cuts
  obtain ⟨store, paths⟩ := formal_coordinates (s := s) formal loc cap typed x.1
  obtain ⟨⟨target, selected, same⟩, layout, under⟩ :=
    value.ref_comparison laws base here argTyped x.2 idx physical cuts
  obtain ⟨w, version, atArg⟩ := Option.bind_eq_some_iff.mp selected
  refine ⟨w, stored, target, ps, ?_, store.trans contents, ?_, physical, same, within, ?_⟩
  · rw [root]; exact version
  · have path := paths r p base
    unfold pathOf at path
    rw [RangeSource.selected, path]
    exact atArg
  rw [version, contents] at layout
  have clear := unmapped_of_within (t := t) (stored := stored) held List.mem_cons_self locs (within locs)
    root version (paths r p base) atArg layout
  intro z mem
  obtain ⟨tail, rfl, takes, shapes⟩ :=
    value.ref_destinations base here contents clear x.2 idx physical below under z mem
  rw [version] at shapes
  exact ⟨r ++ tail, paths _ _ (placeOf_append base tail), takes, fun y pre _ => shapes y pre⟩

/-- A range assembled from covered elements of the original capture.
The argument's ordinal selects the physical element. Its path in the
caller version may begin with a different ordinal. -/
theorem ValueAt.range_write_parts {σ : StateSetting} {st : State σ} {u : SValuation}
    {row : List RowEntry} {alive : String → Prop} {s : Store} {d : FormalReads}
    {ty arg : σ.Ty} {h : Held} {b p : Place} {base : RunBase} {es ks ps : List Place}
    {stored : Owned} {x : String × RowRegion} {t : RefTarget} {ver : String} {mode : Option RangeMode}
    (value : ValueAt σ row alive s t.root d ty h (contentValue (evalAll σ u st) ver))
    (tracked : Tracked row alive t.root d) (formal : st.formal? t.root = some d)
    (root : st.rootVer t.root = some ver) (loc : u.place t.root = some b)
    (cap : contentIn (evalAll σ u st) d.capture = some h)
    {entry : Store} (typed : captureTyped σ ty d.mode entry b h = true)
    (contents : captureContents s h = some stored)
    (held : contentIn (evalAll σ u st) (st.rangeSource t.root x.1).ref = some (.range base es ks))
    (locs : ∀ q ∈ es, (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (argTyped : captureTyped σ arg mode s p (.range base es ks) = true)
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st u t x.1 = true)
    (physical :
      let idx := fun y => ((x.2.positions.map fun z => (z, contentIndex (evalAll σ u st) z)).lookup y).join
      x.2.places σ idx arg (.range base es ks) (some (projectRange s es)) = some ps)
    (below : ∀ z ∈ ps, ∃ (i : Nat) (q : Place) (tail : Path), es[i]? = some q ∧ z = q.below tail ∧
      StateProof.CallWrites.Takes (projectRange s es) (projectRange s es) (i :: tail))
    (each : ∀ q ∈ es, ∃ r, BelowCut row d h q r) :
    DescribeProof.Returns.WriteParts st u s x t (.range base es ks) arg (projectRange s es) := by
  obtain ⟨store, paths⟩ := formal_coordinates (s := s) formal loc cap typed x.1
  obtain ⟨w, version⟩ := Option.isSome_iff_exists.mp (value.present tracked)
  have lands : ∀ q r, BelowCut row d h q r → placeOf h r = some q := by
    rintro q r ⟨_, _, _, _, _, _, tail, path, rfl, rfl⟩
    exact placeOf_append path.place tail
  refine ⟨w, stored, projectRange s es, ps, ?_, store.trans contents, ?_, physical, physical, within, ?_⟩
  · rw [root]; exact version
  · rw [RangeSource.selected]
    apply contents_of
    intro i q slot
    obtain ⟨r, cut⟩ := each q (List.mem_of_getElem? slot)
    have same := cut.window value.agrees
    rw [version] at same
    exact ⟨r, paths r q (lands q r cut), same⟩
  intro z mem
  obtain ⟨i, q, tail, slot, rfl, takes⟩ := below z mem
  have member := List.mem_of_getElem? slot
  obtain ⟨r, cut⟩ := each q member
  obtain ⟨child, found⟩ := EntryFrame.captured_present argTyped q member
  have here : ownedAt s q = some child := by simp only [ownedAt, found]
  have part : (projectRange s es).at? [i] = some child := by
    rw [PlacesAgree.run_part, slot, Option.bind_some, here]
  have placed := lands q r cut
  have atRoot := (content_placeOf s placed).trans here
  rw [contents, Option.bind_some] at atRoot
  have shapes := (value.before_call (part := { path := r ++ tail }) (cut.append tail)).2.1
  rw [version, contents] at shapes
  have atVersion := (cut.window value.agrees).trans here
  rw [version, Option.bind_some] at atVersion
  have named := locs q member
  have clear := unmapped_of_within (t := t) (stored := stored) held member named (within named)
    root version (paths r q placed) atVersion (fun y pre => shapes y (pre.trans (List.prefix_append _ _)))
  exact ⟨r ++ tail, paths _ _ (placeOf_append placed tail),
    DescribeProof.Returns.takes_through atRoot (DescribeProof.Returns.shapes_of_unmapped atRoot clear)
      (DescribeProof.Returns.takes_element part takes), fun y pre _ => shapes y pre⟩

end Kernel.ReferentVersions
