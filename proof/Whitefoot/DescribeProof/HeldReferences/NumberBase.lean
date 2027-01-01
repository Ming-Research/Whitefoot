module

public import Whitefoot.DescribeProof.HeldReferences.ReturnTags
public import Whitefoot.OwnProofs.WordPlaces
public import Whitefoot.DescribeProof.HeldReferences.Settle

/-! # The base of an incoming selection

Even an empty selection has a physical map. Keep the steps from
each writable ancestor to the map. This lets the tag of the map
itself change at a call without admitting a path into the table.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting} {s t : Store} {A B : Place → σ.Ty → Prop} {m : Place}

def MapSafe (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) (m : Place) : Prop :=
  ∃ u, (∀ tag path el, TypeStep σ tag u path el → ∃ k, path = [Layout.slots, k]) ∧
    ∀ x tx, A x tx → (m.below [Layout.lengths]).covers x = false ∧
      (x.covers m = true → LedFrom σ s x tx m u)

theorem MapSafe.wordlike (safe : MapSafe σ s A m) (laws : StateLaws σ) :
    Wordlike σ s A (m.below [Layout.lengths]) := by
  obtain ⟨u, slots, safe⟩ := safe
  rintro y ty ⟨x, tx, here, way⟩
  obtain ⟨off, toMap⟩ := safe x tx here
  refine Bool.eq_false_iff.mpr fun over => ?_
  have above := (covers_comparable (ledFrom_covers way) over).resolve_right (Bool.eq_false_iff.mp off)
  have first := (cover_one above).resolve_right fun eq => by rw [eq, covers_self] at off; cases off
  have top : m.covers (m.below [Layout.lengths]) = true := covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩
  obtain ⟨q, rfl, steps⟩ := ledFrom_split laws (toMap first) way (covers_through top over)
  have pre : [Layout.lengths] <+: q := (List.prefix_append_right_inj m.path).1 (covers_iff.1 over).2
  rcases leads_first steps with ⟨rfl, _⟩ | ⟨p, more, el, rfl, step, _⟩
  · exact absurd (List.prefix_nil.1 pre) (List.cons_ne_nil _ _)
  obtain ⟨k, rfl⟩ := slots _ p el step
  exact (pathsApart_iff.1 (apart_below more (show pathsApart [Layout.slots, k] [Layout.lengths] = true from rfl))).2 pre

theorem MapSafe.reached (safe : MapSafe σ s A m) (laws : StateLaws σ) :
    MapSafe σ s (Reached σ s A) m := by
  have word := safe.wordlike laws
  obtain ⟨u, slots, safe⟩ := safe
  refine ⟨u, slots, fun x tx here => ⟨word x tx here, fun over => ?_⟩⟩
  obtain ⟨y, ty, hy, way⟩ := here
  exact ledFrom_split laws way ((safe y ty hy).2 (covers_through (ledFrom_covers way) over)) over

theorem MapSafe.off (safe : MapSafe σ s A m) {r : Root} (ne : m.root ≠ r) (agree : AgreeOff r s t)
    (sub : ∀ y ty, y.root ≠ r → B y ty → A y ty) : MapSafe σ t B m := by
  obtain ⟨u, slots, safe⟩ := safe
  refine ⟨u, slots, fun x tx hx => ?_⟩
  by_cases eq : x.root = r
  · exact ⟨Bool.eq_false_iff.mpr fun over => ne ((covers_iff.mp over).1.symm.trans eq),
      fun over => (ne ((covers_iff.mp over).1.trans eq)).elim⟩
  have old := safe x tx (sub x tx eq hx)
  exact ⟨old.1, fun over => ledFrom_off agree eq (old.2 over)⟩

theorem MapSafe.sub (safe : MapSafe σ s A m) (sub : ∀ y ty, B y ty → A y ty) : MapSafe σ s B m := by
  obtain ⟨u, slots, safe⟩ := safe
  exact ⟨u, slots, fun x tx hx => safe x tx (sub _ _ hx)⟩

theorem MapSafe.shared (safe : MapSafe σ s A m) {cov : List Place} (same : Shared cov s t)
    (inside : ∀ x tx, A x tx → ∃ y ∈ cov, y.covers x = true) : MapSafe σ t A m := by
  obtain ⟨u, slots, safe⟩ := safe
  exact ⟨u, slots, fun x tx hx => ⟨(safe x tx hx).1, fun over =>
    ledFrom_shared same (inside x tx hx) ((safe x tx hx).2 over)⟩⟩

theorem MapSafe.put (safe : MapSafe σ s A m) {p : Place} {y : Option Held}
    (edit : s.put p y = some t) (off : p.covers m = false) : MapSafe σ t (Spared p A) m := by
  obtain ⟨u, slots, safe⟩ := safe
  refine ⟨u, slots, fun x tx hx => ⟨(safe x tx hx.1).1, fun over => ?_⟩⟩
  obtain ⟨q, rfl, way⟩ := (safe x tx hx.1).2 over
  exact ⟨q, rfl, leads_put edit (fun h => by cases off.symm.trans h) way⟩

theorem MapSafe.returned (safe : MapSafe σ s A m) (same : TagsAbove s t m) :
    MapSafe σ t (UnchangedAbove s t A) m := by
  obtain ⟨u, slots, safe⟩ := safe
  refine ⟨u, slots, fun x tx hx => ⟨(safe x tx hx.1).1, fun over => ?_⟩⟩
  obtain ⟨q, rfl, way⟩ := (safe x tx hx.1).2 over
  refine ⟨q, rfl, leads_congr way fun d pre ne => same (x.below d) ?_ fun eq => ne ?_⟩
  · exact covers_iff.2 ⟨rfl, (List.prefix_append_right_inj x.path).2 pre⟩
  · exact List.append_cancel_left (show x.path ++ d = x.path ++ q from congrArg Place.path eq)

/-- No steps lead into the table beside the entries of a map that is one of the places. -/
theorem mapSafe_of (al : Aligned σ s A) {u : σ.Ty} (here : A m u)
    (slots : ∀ tag path el, TypeStep σ tag u path el → ∃ k, path = [Layout.slots, k]) : MapSafe σ s A m := by
  refine ⟨u, slots, fun x tx hx => ⟨Bool.eq_false_iff.mpr fun over => ?_, fun over => al x tx m u hx here over⟩⟩
  have top : m.covers (m.below [Layout.lengths]) = true := covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩
  obtain ⟨q, rfl, steps⟩ := al m u x tx here hx (covers_through top over)
  have pre : [Layout.lengths] <+: q := (List.prefix_append_right_inj m.path).1 (covers_iff.1 over).2
  rcases leads_first steps with ⟨rfl, _⟩ | ⟨p, more, el, rfl, step, _⟩
  · exact absurd (List.prefix_nil.1 pre) (List.cons_ne_nil _ _)
  obtain ⟨k, rfl⟩ := slots _ p el step
  exact (pathsApart_iff.1 (apart_below more (show pathsApart [Layout.slots, k] [Layout.lengths] = true from rfl))).2 pre

/-- The steps of a map's type are to its entries. -/
theorem map_steps (laws : StateLaws σ) {u e : σ.Ty} (entry : σ.entry u = some e) (layout : σ.slotsPath u = [Layout.slots]) :
    ∀ tag path el, TypeStep σ tag u path el → ∃ k, path = [Layout.slots, k] := by
  obtain ⟨noElement, noField, noPayload⟩ := laws.entry_alone u e entry
  intro tag path el step
  cases step with
  | field f i _ h => rw [noField] at h; cases h
  | payload vn f vs i _ _ h => rw [noPayload] at h; cases h
  | slot k _ h => rw [noElement] at h; cases h
  | entry k _ h => exact ⟨k, by simp [RelSetting.slotPath, layout]⟩

variable {st : State σ} {v : SValuation} {tg : RefTarget} {x : String}

theorem alike_symm {T : State σ} {w : SValuation} (alike : ClauseReads.TargetAlike st T v w tg) :
    ClauseReads.TargetAlike T st w v tg := by
  obtain ⟨k, k', b, hk, hk', vk, vk', tk, tk'⟩ := alike.ver
  exact ⟨alike.place.symm, ⟨k', k, b, hk', hk, vk', vk, tk', tk⟩, alike.formal.symm,
    fun c hc => (alike.parent c (alike.proj.symm.trans hc)).symm, fun y mem => (alike.path y mem).symm,
    fun y mem => ⟨(alike.taken y mem).1.symm, (alike.taken y mem).2.symm⟩, fun c hc => (alike.passed c hc).symm⟩

/-- A target that starts at a formal's own run names the map `m` in one of the run's
elements. -/
def Outside (st : State σ) (v : SValuation) (tg : RefTarget) (m : Place) : Prop :=
  tg.path = [] → ∀ c, st.projectionOf tg.root = some c →
    ∃ g, contentIn (evalAll σ v st) c = some g ∧ g.holds m = true

theorem Outside.move {T : State σ} {w : SValuation} (was : Outside st v tg m)
    (alike : ClauseReads.TargetAlike st T v w tg) : Outside T w tg m := by
  intro nil c proj
  have before := alike.proj.symm.trans proj
  obtain ⟨g, cap, holds⟩ := was nil c before
  exact ⟨g, (alike.parent _ before).trans cap, holds⟩

def KeyedRoot (st : State σ) (v : SValuation) (tg : RefTarget) (m : Place) : Prop :=
  tg.path = [] ∧ v.place tg.root = some m ∧
    ∃ c es ks, st.projectionOf tg.root = some c ∧
      contentIn (evalAll σ v st) c = some (.range ⟨m, none⟩ es ks) ∧
      ∀ y ∈ es, ∃ k, y = m.below [Layout.slots, k]

theorem KeyedRoot.move {T : State σ} {w : SValuation} (was : KeyedRoot st v tg m)
    (alike : ClauseReads.TargetAlike st T v w tg) : KeyedRoot T w tg m := by
  obtain ⟨nil, addr, c, es, ks, proj, cap, slots⟩ := was
  exact ⟨nil, alike.place.trans addr, c, es, ks, alike.proj.trans proj, (alike.parent _ proj).trans cap, slots⟩

/-- The root of a run of entries selected in a map that the function itself reaches.

- `outside`: the map is not the one a formal's own run was selected in.
- `recorded`: the target has the projection its root has.
- `sunk`: a part of the map lies in a slot of the storage the target's path names, where
  that has elements. -/
structure LocalRoot (σ : StateSetting) (st : State σ) (v : SValuation) (tg : RefTarget) (m : Place) : Prop where
  outside : Outside st v tg m
  recorded : tg.projection = st.projectionOf tg.root
  sunk : ∀ el r, pastAt σ st v tg m = some (el, r) → σ.element el = none ∨ (slotUnder σ el r).isSome = true

theorem LocalRoot.move {T : State σ} {w : SValuation} (was : LocalRoot σ st v tg m)
    (alike : ClauseReads.TargetAlike st T v w tg) : LocalRoot σ T w tg m :=
  ⟨was.outside.move alike, was.recorded.trans alike.proj.symm,
    fun el r here => was.sunk el r ((alike.past_ m).symm.trans here)⟩

/-- The root of a run of entries selected in the map `m`. -/
def RunRoot (σ : StateSetting) (st : State σ) (v : SValuation) (tg : RefTarget) (m : Place) : Prop :=
  KeyedRoot st v tg m ∨ LocalRoot σ st v tg m

/-- Joining or slicing changes the capture but retains the path to its map. -/
theorem RunRoot.retarget {next : RefTarget} (was : RunRoot σ st v tg m)
    (root : next.root = tg.root) (path : next.path = tg.path)
    (recorded : tg.projection = st.projectionOf tg.root → next.projection = st.projectionOf next.root) :
    RunRoot σ st v next m := by
  rcases was with formal | localMap
  · left
    unfold KeyedRoot
    rw [root, path]
    exact formal
  · have proj := recorded localMap.recorded
    refine .inr ⟨?_, proj, fun el r hit => localMap.sunk el r ?_⟩
    · unfold Outside
      rw [root, path]
      exact localMap.outside
    · unfold pastAt RefTarget.past RefTarget.start at hit ⊢
      rw [proj, root, path, ← localMap.recorded] at hit
      exact hit

theorem RunRoot.move {T : State σ} {w : SValuation} (was : RunRoot σ st v tg m)
    (alike : ClauseReads.TargetAlike st T v w tg) : RunRoot σ T w tg m :=
  was.imp (·.move alike) (·.move alike)

def TracksRun (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) : Prop :=
  ∀ m es ks t ty, contentIn (evalAll σ v st) x = some (.range ⟨m, none⟩ es ks) →
    st.tyOf x = some t → σ.referent t = some ty → st.placesKnown x = true →
    ∀ tg ∈ (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)),
      RunRoot σ st v tg m ∧ MapSafe σ s A m

theorem TracksRun.change (was : TracksRun st v s A x)
    (move : ∀ m es ks, contentIn (evalAll σ v st) x = some (.range ⟨m, none⟩ es ks) →
      ∀ u ty, st.tyOf x = some u → σ.referent u = some ty → st.placesKnown x = true →
      MapSafe σ s A m → MapSafe σ t B m) : TracksRun st v t B x := by
  intro m es ks u ty val type ref known tg mem
  obtain ⟨root, safe⟩ := was m es ks u ty val type ref known tg mem
  exact ⟨root, move m es ks val u ty type ref known safe⟩

end Kernel.DescribeProof.HeldReferences
