module

public import Whitefoot.DescribeProof.HostPassed
public import Whitefoot.DescribeProof.Returns.WholeWrites
public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.StateProof.DomainAtom

/-!
# The order of writes through host references

Each whole reference contributes one group. A projected range contributes
the physical places in capture order, including the empty list when the
projection has length zero.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {s : Store}

private theorem projected_order {es ps : List Place} {b : RunBase} {ks : List Place}
    (part : Nat → ObservedPart) (path : ∀ i, (part i).path = [i])
    (direct : ∀ i, (part i).support = false)
    (found : (((List.range es.length).map part).filter fun p => !p.support).mapM
      (physicalObservation (.range b es ks)) = some ps) : ps = es := by
  rw [List.filter_eq_self.2 (by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp [direct])] at found
  have len : ps.length = es.length := by simpa using DomainAtom.mapM_length found
  apply List.ext_getElem?
  intro i
  by_cases lt : i < es.length
  · have here : ((List.range es.length).map part)[i]? = some (part i) := by
      rw [List.getElem?_map, List.getElem?_range lt, Option.map_some]
    obtain ⟨q, physical, after⟩ := FormsProof.mapM_get _ _ found i _ here
    rw [after]
    simpa [physicalObservation, path, List.getElem?_eq_getElem lt] using physical.symm
  · rw [List.getElem?_eq_none (by rw [len]; exact Nat.le_of_not_lt lt),
      List.getElem?_eq_none (Nat.le_of_not_lt lt)]

private theorem whole_order {idx : String → Option Int} {ty : σ.Ty} {h : Held} {ps : List Place}
    (resolved : RowRegion.places σ { path := [] } idx ty h (captureContents s h) = some ps) :
    ps = h.targets.getD [] := by
  unfold RowRegion.places at resolved
  dsimp only at resolved
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp resolved
  cases h with
  | owned w =>
    change (none : Option (List Place)) = some ps at found
    cases found
  | ref p ks =>
    change some [Place.mk p.root (p.path ++ [])] = some ps at found
    simpa [Held.targets] using (Option.some.inj found).symm
  | range b es ks =>
    change ((observePath σ idx [] [] ty (some (projectRange s es)) true).filter
      fun p => !p.support).mapM (physicalObservation (.range b es ks)) = some ps at found
    unfold observePath at found
    simp only [↓reduceIte] at found
    split at found
    · rename_i _ _ _ slots _ eq
      obtain rfl := Option.some.inj eq
      rw [projectRange_count] at found
      refine projected_order _ ?_ ?_ found <;> intro i <;> rfl
    · cases found

variable {st : State σ} {info : CallInfo σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}

/-- A plain reference without recorded locations uses its typed path. -/
def PlainReference (st : State σ) (ref : String) (t : RefTarget) (h : Held) : Prop :=
  ∃ q ks, h = .ref q ks ∧ st.formal? t.root = none ∧ t.capture = .plain ∧
    (st.writeSource (st.locationsOf t) t.root ref).locs = []

/-- Even when the source lists locations, an empty capture has no
elements to place. The selected target supplies the root version. -/
theorem within_empty {t : RefTarget} {ref : String} {arg : Held} {ty : σ.Ty}
    (ordinary : t.entriesLength = false) (target : targetAt σ st v s t arg ty = true)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root ref).ref = some arg)
    (empty : heldPlaces arg = []) : heldWithin σ st v t ref = true := by
  obtain ⟨_, ver, _, _, root, _⟩ := sourceAt_of_targetAt
    (v' := v) (memo := evalAll σ v st) (tyOf := st.tyOf) target
    (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  change contentIn (evalAll σ v st) (st.writeSource (st.locationsOf t) t.root ref).ref = some arg at held
  simp [heldWithin, ordinary, root, RangeSource.within, held, empty]

/-- Substituting the reference name cannot introduce a selector into
a whole host effect. Both resolutions therefore have to give exactly
the capture's list, even when the list is empty. -/
theorem resolve_whole {x : String × RowRegion} {a : ArrivalAt σ} {t : RefTarget}
    {h : Held} {ty : σ.Ty} {p : Place} {mode : Option RangeMode}
    (laws : StateLaws σ) (formed : info.formedIn st = true)
    (bare : ∀ w ∈ σ.rowWrites info.callee, w.2 = { path := [] })
    (mem : x ∈ callWrites σ info st.canon) (cover : CoversUnder σ st a v)
    (only : chosenTargets st v x = [t]) (target : targetAt σ st v a.store t h ty = true)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some h)
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (typed : captureTyped σ ty mode a.store p h = true)
    (parts : ∀ actual, captureContents a.store h = some actual → x.2 = { path := [] } →
      ¬ PlainReference st x.1 t h → Returns.ResolveParts st v a.store x t h ty actual) :
    rowPlaces σ st v a.store x.1 t x.2 = some (h.targets.getD []) := by
  have whole : x.2 = { path := [] } := by
    obtain ⟨⟨name, region⟩, listed, act⟩ := List.mem_filterMap.mp mem
    have eq : region = { path := [] } := bare _ listed
    subst region
    unfold CallInfo.actualWrite at act
    obtain ⟨r, _, eq⟩ := Option.bind_eq_some_iff.mp act
    have same : ((st.canon r, if (σ.rowOp info.callee).isSome then { path := [] } else { path := [] }) :
        String × RowRegion) = x := Option.some.inj eq
    rw [ite_self] at same
    rw [← same]
  obtain ⟨_, actual, here, _⟩ := Returns.write_capture (s := a.store) typed (fun _ _ => rfl)
  have resolvedParts : Returns.ResolveParts st v a.store x t h ty actual := by
    by_cases direct : PlainReference st x.1 t h
    · obtain ⟨q, ks, rfl, ordinary, plain, empty⟩ := direct
      unfold Returns.ResolveParts
      rw [ordinary, plain]
      exact ⟨fun _ => Returns.plain_unmapped laws cover ordinary plain target here,
        fun ne => (ne empty).elim, fun ne => (ne whole).elim⟩
    exact parts actual here whole direct
  have written := resolvedParts.written laws held cover target typed here
  obtain ⟨ps, resolved⟩ := written.resolve (Returns.written_ordinary formed mem only) only held type here
  have physical := Returns.physical_places resolved held type
  rw [whole] at physical
  rw [resolved, whole_order physical]

/-- Forget only the symbolic root labels. No sorting or deduplication
is permitted before pairing the response with the selected places. -/
theorem ordered_places (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params)
    (bare : ∀ w ∈ σ.rowWrites info.callee, w.2 = { path := [] })
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v w = [t] ∧
      rowPlaces σ st v s w.1 t w.2 = some qs) :
    (callPlaces σ st info v s).map Prod.snd =
      (σ.rowWrites info.callee).flatMap fun w => selectedBy params w.1 := by
  unfold callPlaces callWrites
  generalize rows : σ.rowWrites info.callee = entries
  have sub : ∀ x ∈ entries, x ∈ σ.rowWrites info.callee := by rw [rows]; exact fun _ hx => hx
  clear rows
  induction entries with
  | nil => rfl
  | cons w ws ih =>
    have tail := ih fun x hx => sub x (List.mem_cons_of_mem _ hx)
    have mem := sub w List.mem_cons_self
    obtain ⟨name, region⟩ := w
    have whole : region = { path := [] } := bare _ mem
    subst region
    obtain ⟨ref, row, actual, _⟩ := (Extend.callFormed_of formed).writes _ mem
    have unfolded := actual
    unfold CallInfo.actualWrite at unfolded
    obtain ⟨r, lookup, eq⟩ := Option.bind_eq_some_iff.mp unfolded
    change info.refs.lookup name = some r at lookup
    have same : ((st.canon r, if (σ.rowOp info.callee).isSome then { path := [] } else { path := [] }) :
        String × RowRegion) = (ref, row) := Option.some.inj eq
    rw [ite_self] at same
    cases same
    obtain ⟨a, ha, named, ty, refers, tp, held⟩ := Returns.reference_entry formed args lookup
    obtain ⟨t, ps, only, resolved⟩ := one _ (List.mem_filterMap.mpr ⟨_, mem, actual⟩)
    have canon := Growing.canon_of_has well (has_of_tyOf tp)
    have places := Returns.physical_places (h := a.held) (ty := ty) resolved
      (by change contentIn _ (st.canon (st.canon r)) = _; rw [canon, held])
      (by change (st.tyOf (st.canon (st.canon r))).bind σ.referent = _; rw [canon, tp]; exact refers)
    have order : ps = selectedBy params name := by
      rw [selectedBy, ← named, FormsProof.lookup_named (List.nodup_cons.mp args.2.1).2 ha]
      exact whole_order places
    unfold chosenTargets at only
    rw [List.filterMap_cons_some actual]
    simp only [List.flatMap_cons, List.map_append, tail, only, List.flatMap_nil, List.append_nil,
      resolved, Option.getD_some, List.map_map, Function.comp_def, List.map_id', order]

end Kernel.DescribeProof.HostCalls
