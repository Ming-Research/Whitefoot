module

public import Whitefoot.DescribeProof.HeldReferences.Resolved
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# A reference formed of another one is settled

A part of what a reference refers to (`part_settled`), a part of a run (`shorter_settled`)
and a run of the elements of the one place a reference refers to (`run_settled`): each
selects a target that resolves to what the new reference holds, whose places steps of
types lead to from those the older one resolves through.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Writes ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-! ## What the paths of a target's root start from -/

/-- The place of a target's root, the type of its version and what its paths start from:
that place, or the elements of the run a parameter was passed, which lie apart. -/
structure Stand (σ : StateSetting) (st : State σ) (v : SValuation) (root : String) (p : Place) (baseTy : σ.Ty)
    (parent : Held) : Prop where
  place : v.place root = some p
  typed : (st.rootVer root).bind st.tyOf = some baseTy
  from_ : parentIn (evalAll σ v st) (st.projectionOf root) p = some parent
  kind : (st.projectionOf root = none ∧ ∃ ks, parent = .ref p ks) ∨
    ∃ c b es ks, st.projectionOf root = some c ∧ parent = .range b es ks ∧ placesApart es = true

theorem stand_of {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {root ver : String}
    {p : Place} {baseTy : σ.Ty} {parent : Held} (hp : v.place root = some p) (hr : st.rootVer root = some ver)
    (hty : st.tyOf ver = some baseTy) (hb : parentIn (evalAll σ v st) (st.projectionOf root) p = some parent) :
    Stand σ st v root p baseTy parent := by
  refine ⟨hp, by rw [hr, Option.bind_some, hty], hb, ?_⟩
  cases proj : st.projectionOf root with
  | none =>
    rw [proj] at hb
    exact .inl ⟨rfl, _, (Option.some.inj hb).symm⟩
  | some c =>
    rw [proj] at hb
    obtain ⟨d, formal, mode, rfl⟩ := projection_formal proj
    obtain ⟨p', h, ty, _, content, _, typed⟩ := formal_captured cover (mem_of_lookup _ hr) formal
    have same : h = parent := Option.some.inj (content.symm.trans hb)
    subst same
    cases h with
    | owned _ => cases typed
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      rw [Option.isNone_iff_eq_none.1 typed.1.1] at mode
      cases mode
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      exact .inr ⟨_, b, es, ks, rfl, rfl, typed.1.1.2⟩

theorem Stand.apart {st : State σ} {v : SValuation} {root : String} {p : Place} {baseTy : σ.Ty} {parent : Held}
    (stand : Stand σ st v root p baseTy parent) : ∀ b es ks, parent = .range b es ks → placesApart es = true := by
  intro b es ks eq
  rcases stand.kind with ⟨_, ks', eq'⟩ | ⟨_, b', es', ks', _, eq', apart⟩
  · rw [eq] at eq'
    cases eq'
  · rw [eq] at eq'
    cases eq'
    exact apart

/-- A place lies in what a root's paths start from where one of the places of that is above
it. -/
theorem inside_iff {st : State σ} {v : SValuation} {tg : RefTarget} {p : Place} {baseTy : σ.Ty} {parent : Held}
    (stand : Stand σ st v tg.root p baseTy parent) {q : Place} :
    Inside st tg p parent q ↔ ∃ y ∈ heldPlaces parent, y.covers q = true := by
  unfold Inside State.rangeSource RangeSource.versionPath
  rcases stand.kind with ⟨proj, ks, rfl⟩ | ⟨c, b, es, ks, proj, rfl, _⟩
  · rw [proj]
    cases over : p.covers q with
    | false => simp [heldPlaces, over, guard, option_failure]
    | true => simp [heldPlaces, over, guard]
  · rw [proj]
    dsimp only
    cases found : es.find? fun y : Place => y.covers q with
    | none =>
      constructor
      · intro h
        cases h
      · rintro ⟨y, mem, over⟩
        exact absurd over (List.find?_eq_none.1 found y mem)
    | some y =>
      constructor
      · exact fun _ => ⟨y, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
      · exact fun _ => rfl

theorem inside_below {st : State σ} {v : SValuation} {tg : RefTarget} {p : Place} {baseTy : σ.Ty} {parent : Held}
    (stand : Stand σ st v tg.root p baseTy parent) {q x : Place} (h : Inside st tg p parent q)
    (over : q.covers x = true) : Inside st tg p parent x := by
  obtain ⟨y, mem, above⟩ := (inside_iff stand).1 h
  exact (inside_iff stand).2 ⟨y, mem, covers_through above over⟩

theorem inside_selected {st : State σ} {v : SValuation} {s : Store} {idx : String → Option Int} {tg : RefTarget}
    {p : Place} {baseTy : σ.Ty} {parent : Held} (stand : Stand σ st v tg.root p baseTy parent) {path : SPath} {q : Place}
    (sel : selectedPlace σ s idx baseTy parent path = some q) : Inside st tg p parent q := by
  obtain ⟨y, mem, over⟩ := source_covers sel
  exact (inside_iff stand).2 ⟨y.1, places_held mem, over⟩

/-- What a path selects from the place of an ordinary root for no step is that place. -/
theorem path_selected {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p q : Place} {baseTy : σ.Ty}
    {parent : Held} (stand : Stand σ st v tg.root p baseTy parent) :
    selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path = some q →
      pathPlace σ st v s tg p baseTy parent = some q := by
  intro sel
  unfold pathPlace
  by_cases e : tg.path = []
  · rw [ite_eq_left (List.isEmpty_iff.2 e)]
    rw [e] at sel
    rcases stand.kind with ⟨_, ks, rfl⟩ | ⟨c, b, es, ks, _, rfl, _⟩
    · exact sel
    · simp [selectedPlace] at sel
  · rw [ite_eq_right fun h => e (List.isEmpty_iff.1 h)]
    exact sel

/-- What is left of a path below the place a target's path names, or nothing: no path from
the run a parameter was passed itself names one place. -/
theorem past_known (laws : StateLaws σ) {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p q : Place}
    {baseTy : σ.Ty} {parent : Held} (stand : Stand σ st v tg.root p baseTy parent)
    (proj : tg.projection = st.projectionOf tg.root) (known : pathPlace σ st v s tg p baseTy parent = some q) :
    (∃ bt, pathTy σ baseTy tg.path = some bt ∧ ∀ r, pastAt σ st v tg ⟨q.root, q.path ++ r⟩ = some (bt, r)) ∨
      ∀ x, pastAt σ st v tg x = none := by
  have open_ : ∀ x, pastAt σ st v tg x = tg.past σ (contentIndex (evalAll σ v st)) (some p)
      (tg.projection.bind (contentIn (evalAll σ v st))) (some baseTy) x := by
    intro x
    unfold pastAt
    rw [stand.place, stand.typed]
  have from_ := stand.from_
  rcases stand.kind with ⟨none_, ks, rfl⟩ | ⟨c, b, es, ks, some_, rfl, _⟩
  · have sel : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy (.ref p ks) tg.path = some q := by
      unfold pathPlace at known
      by_cases e : tg.path = []
      · rw [ite_eq_left (List.isEmpty_iff.2 e)] at known
        rw [e]
        exact known
      · rw [ite_eq_right fun h => e (List.isEmpty_iff.1 h)] at known
        exact known
    obtain ⟨bt, typed, each⟩ := selected_past laws (parent := tg.projection.bind (contentIn (evalAll σ v st)))
      (.inl ⟨proj.trans none_, ks, rfl⟩) sel
    exact .inl ⟨bt, typed, fun r => (open_ _).trans (each r)⟩
  · have content : tg.projection.bind (contentIn (evalAll σ v st)) = some (.range b es ks) := by
      rw [some_] at from_
      rw [proj, some_]
      exact from_
    by_cases e : tg.path = []
    · refine .inr fun x => (open_ x).trans ?_
      unfold RefTarget.past RefTarget.start
      rw [proj, some_, e]
      cases (some c : Option String).bind (contentIn (evalAll σ v st)) with
      | none => rfl
      | some g => cases g <;> rfl
    · unfold pathPlace at known
      rw [ite_eq_right fun h => e (List.isEmpty_iff.1 h)] at known
      obtain ⟨bt, typed, each⟩ := selected_past laws (parent := tg.projection.bind (contentIn (evalAll σ v st)))
        (.inr ⟨c, b, es, ks, proj.trans some_, content, rfl⟩) known
      exact .inl ⟨bt, typed, fun r => (open_ _).trans (each r)⟩

/-! ## Two targets of one path -/

theorem past_alike {st : State σ} {v : SValuation} {t t' : RefTarget} (root : t'.root = t.root) (path : t'.path = t.path)
    (proj : t'.projection = t.projection) (x : Place) : pastAt σ st v t' x = pastAt σ st v t x := by
  unfold pastAt RefTarget.past RefTarget.start
  rw [root, path, proj]

theorem pathPlace_alike {st : State σ} {v : SValuation} {s : Store} {t t' : RefTarget} {p : Place} {baseTy : σ.Ty}
    {parent : Held} (path : t'.path = t.path) :
    pathPlace σ st v s t' p baseTy parent = pathPlace σ st v s t p baseTy parent := by
  unfold pathPlace
  rw [path]

theorem inside_alike {st : State σ} {t t' : RefTarget} {p q : Place} {parent : Held} (root : t'.root = t.root) :
    Inside st t' p parent q ↔ Inside st t p parent q := by
  unfold Inside
  rw [root]

theorem runThere_alike {st : State σ} {v : SValuation} {s : Store} {t t' : RefTarget} {p b : Place} {baseTy ty : σ.Ty}
    {parent : Held} {es : List Place} (root : t'.root = t.root) (path : t'.path = t.path)
    (leads : ∀ q, q.covers b = true → t'.capture.leadsTo q b = true)
    (was : RunThere σ st v s t p baseTy parent b es ty) : RunThere σ st v s t' p baseTy parent b es ty := by
  obtain ⟨q, known, to_⟩ := was.leads
  exact ⟨was.nodup, was.element, ⟨q, (pathPlace_alike path).trans known, leads q (leadsTo_covers to_)⟩,
    by rw [path, root]; exact was.array, fun x mem => ⟨(was.each x mem).1, (inside_alike root).2 (was.each x mem).2⟩⟩

/-- The place a target's path names is above the array of the run held, or the one place. -/
theorem way_above {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p : Place} {baseTy ty : σ.Ty}
    {parent h : Held} (stand : Stand σ st v tg.root p baseTy parent) (way : WayTo σ st v s tg p baseTy parent ty h) :
    ∃ q, pathPlace σ st v s tg p baseTy parent = some q ∧ ∀ x ∈ anchors h, q.covers x = true := by
  cases h with
  | owned _ => exact way.elim
  | range b es ks =>
    obtain ⟨q, known, to_⟩ := way.2.leads
    refine ⟨q, known, fun x mem => ?_⟩
    rw [List.mem_singleton.1 mem]
    exact leadsTo_covers to_
  | ref q0 ks =>
    rcases way with ⟨_, _, sel⟩ | ⟨_, _, ⟨q, known, over⟩, _⟩ | ⟨_, _, _, g, _, _, _, _, sel, rest⟩
    · refine ⟨q0, path_selected stand sel, fun x mem => ?_⟩
      rw [List.mem_singleton.1 mem]
      exact covers_self _
    · refine ⟨q, known, fun x mem => ?_⟩
      rw [List.mem_singleton.1 mem]
      exact over
    · obtain ⟨y, mem, above⟩ := source_covers sel
      rcases rest with ⟨b, es, ks', rfl, run, _⟩ | ⟨q', ks', rfl, ⟨q, known, over⟩, _⟩
      · obtain ⟨q, known, to_⟩ := run.leads
        refine ⟨q, known, fun x here => ?_⟩
        rw [List.mem_singleton.1 here]
        exact covers_through (leadsTo_covers to_) (covers_through (run.each y.1 (places_held mem)).1 above)
      · refine ⟨q, known, fun x here => ?_⟩
        rw [List.mem_singleton.1 here]
        rw [List.mem_singleton.1 mem] at above
        exact covers_through over above

/-- The one place a reference refers to lies in what its root's paths start from. -/
theorem way_inside {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p q : Place} {ks : List Place}
    {baseTy ty : σ.Ty} {parent : Held} (stand : Stand σ st v tg.root p baseTy parent)
    (way : WayTo σ st v s tg p baseTy parent ty (.ref q ks)) : Inside st tg p parent q := by
  rcases way with ⟨_, _, sel⟩ | ⟨_, _, _, inside⟩ | ⟨_, _, _, g, _, _, _, _, sel, rest⟩
  · exact inside_selected stand sel
  · exact inside
  · obtain ⟨y, mem, above⟩ := source_covers sel
    rcases rest with ⟨b, es, ks', rfl, run, _⟩ | ⟨q', ks', rfl, _, inside⟩
    · exact inside_below stand (run.each y.1 (places_held mem)).2 above
    · rw [List.mem_singleton.1 mem] at above
      exact inside_below stand inside above

/-! ## What the root's paths start from, above what a part refers to -/

theorem inside_held {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p : Place}
    {baseTy ty : σ.Ty} {parent h : Held} (stand : Stand σ st v tg.root p baseTy parent)
    (way : WayTo σ st v s tg p baseTy parent ty h) {z : Place} (mem : z ∈ heldPlaces h) :
    Inside st tg p parent z := by
  cases h with
  | owned => cases mem
  | ref =>
    rw [List.mem_singleton.mp mem]
    exact way_inside stand way
  | range => exact (way.2.each z mem).2

/-- A projected child and the place it came from are under the same
parent element, including when a header retained no path steps. -/
theorem base_placed {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget} {h : Held}
    {ty : σ.Ty} (was : Settled σ st v s A tg h ty) {p z x : Place} {ver : String} {baseTy : σ.Ty} {parent : Held}
    (stand : Stand σ st v tg.root p baseTy parent) (hr : st.rootVer tg.root = some ver)
    (way : WayTo σ st v s tg p baseTy parent ty h) (held : z ∈ heldPlaces h)
    (below : z.covers x = true) {y : Place × σ.Ty} (mem : y ∈ parent.typedPlaces baseTy)
    (above : y.1.covers x = true) : Placed σ s A y := by
  have typed := stand.typed
  rw [hr] at typed
  refine was.base p ver baseTy parent stand.place hr typed stand.from_ y mem ⟨z, .inr held, ?_⟩
  obtain ⟨w, hw, over⟩ := (inside_iff stand).1 (inside_held stand way held)
  have hy := places_held mem
  have apart := stand.apart
  cases parent with
  | owned => cases hw
  | ref =>
    rw [List.mem_singleton.mp hy, ← List.mem_singleton.mp hw]
    exact over
  | range b es ks =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (show w ∈ es from hw)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (show y.1 ∈ es from hy)
    have same := placesApart_index (apart b es ks rfl) hi hj (covers_through over below) above
    rw [same, hj] at hi
    rw [Option.some.inj hi]
    exact over

/-! ## The path left below a slot -/

/-- What is left of a path: none, where the target's path names the place itself, of its
type, or one that starts with a slot where the type there has elements. -/
def Sunk (σ : StateSetting) (el : σ.Ty) (r : Path) (ty : σ.Ty) : Prop :=
  (r = [] ∧ el = ty) ∨ (r ≠ [] ∧ (σ.element el = none ∨ (slotUnder σ el r).isSome = true))

theorem sunk_led (laws : StateLaws σ) {el ty ty' : σ.Ty} {r q : Path} {tags : Path → Option Nat} (was : Sunk σ el r ty)
    (way : TypeLeads σ tags ty q ty') : Sunk σ el (r ++ q) ty' := by
  rcases was with ⟨rfl, rfl⟩ | ⟨ne, slot⟩
  · rw [List.nil_append]
    by_cases e : q = []
    · subst e
      rcases leads_first way with ⟨_, eq⟩ | ⟨t, u, mid, eq, step, _⟩
      · exact .inl ⟨rfl, eq⟩
      · exact absurd (List.append_eq_nil_iff.1 eq.symm).1 (typeStep_ne_nil step)
    · exact .inr ⟨e, led_slot laws way e⟩
  · exact .inr ⟨fun e => ne (List.append_eq_nil_iff.1 e).1, slot.imp id fun some_ => slot_below some_ q⟩

/-- What a path selects from what a reference holds is a place steps lead to from one it
selects, of the type the path gives. -/
theorem source_typed (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {g : Held} {ty el : σ.Ty} {path : SPath}
    {q : Place} (sel : selectedPlace σ s idx ty g path = some q) (typed : pathTy σ ty path = some el) :
    ∃ y ∈ g.typedPlaces ty, LedFrom σ s y.1 y.2 q el := by
  cases g with
  | owned w => simp [selectedPlace] at sel
  | ref y ks => exact ⟨(y, ty), List.mem_cons_self, ledFrom_walk sel typed laws⟩
  | range b es ks =>
    obtain ⟨i, rest, z, mid, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    have typed' : pathTy σ mid rest = some el := by
      rw [pathTy, hel] at typed
      exact typed
    exact ⟨(e, mid), List.mem_flatMap.2 ⟨mid, by rw [hel]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨e, List.mem_of_getElem? hq, rfl⟩⟩, ledFrom_walk sel typed' laws⟩

/-- What is left of the path of a place a settled reference refers to, with that of one steps
lead to from it. -/
theorem past_led (laws : StateLaws σ) {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p q y x : Place}
    {baseTy ty ty' : σ.Ty} {parent : Held} (stand : Stand σ st v tg.root p baseTy parent)
    (proj : tg.projection = st.projectionOf tg.root) (known : pathPlace σ st v s tg p baseTy parent = some q)
    (over : q.covers y = true) (sunk : ∀ el r, pastAt σ st v tg y = some (el, r) → Sunk σ el r ty)
    (way : LedFrom σ s y ty x ty') : ∀ el r, pastAt σ st v tg x = some (el, r) → Sunk σ el r ty' := by
  intro el r here
  rcases past_known laws stand proj known with ⟨bt, _, each⟩ | none_
  · obtain ⟨r0, rfl⟩ := covers_split over
    obtain ⟨u, rfl, way⟩ := way
    have eq : (⟨q.root, q.path ++ r0⟩ : Place).below u = ⟨q.root, q.path ++ (r0 ++ u)⟩ := by
      simp [Place.below]
    rw [eq, each] at here
    cases here
    exact sunk_led laws (sunk _ r0 (each r0)) way
  · rw [none_] at here
    cases here

end HeldReferences
end DescribeProof
end Kernel
