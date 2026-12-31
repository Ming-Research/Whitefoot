module

public import Whitefoot.DescribeProof.HeldReferences.TypedOpen
public import Whitefoot.DescribeProof.HeldReferences.ReturnTags
public import Whitefoot.OwnProofs.WordPlaces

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

variable {st : State σ} {v : SValuation} {tg : RefTarget} {x : String}

def KeyedRoot (st : State σ) (v : SValuation) (tg : RefTarget) (m : Place) : Prop :=
  tg.path = [] ∧ v.place tg.root = some m ∧
    ∃ c es ks, st.projectionOf tg.root = some c ∧
      contentIn (evalAll σ v st) c = some (.range ⟨m, true⟩ es ks) ∧
      ∀ y ∈ es, ∃ k, y = m.below [Layout.slots, k]

theorem KeyedRoot.move {T : State σ} {w : SValuation} (was : KeyedRoot st v tg m)
    (alike : ClauseReads.TargetAlike st T v w tg) : KeyedRoot T w tg m := by
  obtain ⟨nil, addr, c, es, ks, proj, cap, slots⟩ := was
  exact ⟨nil, alike.place.trans addr, c, es, ks, alike.proj.trans proj, (alike.parent _ proj).trans cap, slots⟩

def TracksRun (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) : Prop :=
  ∀ m es ks t ty, contentIn (evalAll σ v st) x = some (.range ⟨m, true⟩ es ks) →
    st.tyOf x = some t → σ.referent t = some ty → st.placesKnown x = true →
    ∀ tg ∈ (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)),
      KeyedRoot st v tg m ∧ MapSafe σ s A m

theorem TracksRun.change (was : TracksRun st v s A x)
    (move : ∀ m es ks, contentIn (evalAll σ v st) x = some (.range ⟨m, true⟩ es ks) →
      ∀ u ty, st.tyOf x = some u → σ.referent u = some ty → st.placesKnown x = true →
      MapSafe σ s A m → MapSafe σ t B m) : TracksRun st v t B x := by
  intro m es ks u ty val type ref known tg mem
  obtain ⟨root, safe⟩ := was m es ks u ty val type ref known tg mem
  exact ⟨root, move m es ks val u ty type ref known safe⟩

end Kernel.DescribeProof.HeldReferences
