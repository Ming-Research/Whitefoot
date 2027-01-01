module

public import Whitefoot.ReferenceSelection

/-! # Reading a binding's captured path

The numbers here are read from the ledger alone. Flattening a cover joins
the saved whole path to the suffix, so an alias can change holder or cross
a header without needing the store in which the prefix was evaluated.
-/

@[expose] public section


namespace Kernel.ReferenceSelection

def literal : Valuation
  | .at n => n
  | _ => 0

def numbered (v : Valuation) (ss : List (StepR String)) :=
  ss.map (StepR.mapSyms (fun i => .at (v i)))

/-- A cover names the root of the path saved at its header. Where the two
differ there is no captured path. -/
def capture (L : Ledger) (a : ActId) (q : TargetPlace) : Option (RPlace String) := do
  let v ← offsetValues (q.offsets.map (launchOffset L a))
  match q.current with
  | none => return ⟨q.place.root, numbered v q.place.steps⟩
  | some t =>
    let e ← L.headers a (targetName t.loop t.holder)
    let b ← e.whole
    guard (b.place.root = q.place.root)
    let w ← offsetValues (b.offsets.map (launchOffset L a))
    return ⟨b.place.root, numbered w b.place.steps ++ numbered v t.steps⟩

variable {x y z : Sel} {ss ts : List (StepR String)} {ds : List Place} {v : Valuation}

theorem Walk.split (a : Walk v x (ss ++ ts) z ds) :
    ∃ y left right, ds = left ++ right ∧ Walk v x ss y left ∧ Walk v y ts z right := by
  induction ss generalizing x ds with
  | nil => exact ⟨x, [], ds, rfl, .nil _, a⟩
  | cons s ss ih =>
    rw [List.cons_append] at a
    cases a with
    | cons head tail =>
      obtain ⟨u, l, r, eq, first, last⟩ := ih tail
      subst_vars
      exact ⟨u, _, r, (List.append_assoc _ _ _).symm, .cons head first, last⟩

theorem Hop.unnumber {s : StepR String}
    (a : Hop literal x (s.mapSyms (fun i => .at (v i))) y ds) : Hop v x s y ds := by
  cases s <;> simp only [StepR.mapSyms] at a <;> cases a
  · exact .field _ _
  · exact .payload _ _ _
  · exact .index _ _ _ (by assumption)
  · exact .element _ _ _ _ _ (by assumption) (by assumption)
  · exact .range _ _ _ _ (by assumption)
  · exact .slice _ _ _ _ _ (by assumption) (by assumption)

theorem Walk.unnumber (a : Walk literal x (numbered v ss) y ds) : Walk v x ss y ds := by
  induction ss generalizing x ds with
  | nil =>
    unfold numbered at a
    cases a
    exact .nil _
  | cons s ss ih =>
    simp only [numbered, List.map_cons] at a
    cases a with
    | cons head tail => exact .cons head.unnumber (ih tail)

theorem of_guard {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases ok : p
  · exact ok
  · simp [guard, ok] at h

/-- The captured path starts at the root of the recorded target. -/
theorem capture_root {L : Ledger} {act : ActId} {q : TargetPlace} {p : RPlace String}
    (got : capture L act q = some p) : p.root = q.place.root := by
  unfold capture at got
  cases values : offsetValues (q.offsets.map (launchOffset L act)) with
  | none => simp [values] at got
  | some v =>
    cases current : q.current with
    | none =>
      simp [values, current] at got
      subst p
      rfl
    | some t =>
      simp only [values, current, Option.bind_eq_bind, Option.bind_some] at got
      obtain ⟨e, _, rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨b, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, same, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨w, _, final⟩ := Option.bind_eq_some_iff.mp rest
      cases final
      exact of_guard same

theorem route_of_capture {L : Ledger} {act : ActId} {q : TargetPlace} {p : RPlace String}
    (got : capture L act q = some p) (walk : Walk literal x p.steps y ds) :
    Route L act q p.root x y ds := by
  unfold capture at got
  cases values : offsetValues (q.offsets.map (launchOffset L act)) with
  | none => simp [values] at got
  | some v =>
    cases current : q.current with
    | none =>
      simp [values, current] at got
      subst p
      exact .path current values walk.unnumber
    | some t =>
      simp only [values, current, Option.bind_eq_bind, Option.bind_some] at got
      obtain ⟨e, entry, rest⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨b, whole, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨w, saved, final⟩ := Option.bind_eq_some_iff.mp rest
      cases final
      obtain ⟨u, l, r, rfl, first, last⟩ := Walk.split (ss := numbered w b.place.steps)
        (ts := numbered v t.steps) walk
      exact .cover t e b current entry whole saved values first.unnumber last.unnumber

/-! ## The launch list -/

def Present (st : Store) (ps : List Place) : Prop :=
  ps.isEmpty = false ∧ ps.all st.placeExists = true

/-- The witness names the candidate of this binding even if a different
alternative happens to select the same elements. -/
structure Selected (L : Ledger) (st : Store) (act : ActId) (r : String) (q : ResolvedPlace)
    (h : Held) (ps : List Place) : Prop where
  binding : st.root? (.binding act r) = some h
  targets : h.targets = some ps
  ordered : formedTargets L st act q = some ps

theorem selected {src : Source} {L : Ledger} {m : Machine SourcePt} {f : Frame SourcePt} {r : String}
    {q : ResolvedPlace} {p : RPlace String} {h : Held}
    (read : m.store.root? (.binding (owner f r) r) = some h)
    (held : Holds h y) (got : capture L f.act q.toTargetPlace = some p)
    (root : RootAt m.store (homesOf src L f) p.root x)
    (walk : Walk literal x p.steps y ds) (reads : Readable m.store ds)
    (name : openingKey f.act (.binding f.act r) = false) (ordinary : Ordinary f ds) :
    Selected L (siteStore src L m f) f.act r q (h.renamed (names f)) (y.places.map (Place.renamed (names f))) := by
  refine ⟨siteLookup name read, ?_, (route_of_capture got walk).select root reads ordinary⟩
  rw [← rename_places]
  exact (held.renamed _).targets

theorem formed {L : Ledger} {st : Store} {act : ActId} {r : String} {qs : List (Option ResolvedPlace)}
    {h : Held} {ps : List Place} (binding : st.root? (.binding act r) = some h)
    (targets : h.targets = some ps)
    (known : none ∉ qs → Present st ps → ∃ q, some q ∈ qs ∧ Selected L st act r q h ps) :
    holdsFormed L st act r qs = true := by
  simp only [holdsFormed, binding, Option.bind_some, targets]
  by_cases empty : ps.isEmpty = true
  · simp [empty]
  by_cases exists_ : ps.all st.placeExists = true
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    by_cases unresolved : none ∈ qs
    · exact ⟨none, unresolved, rfl⟩
    obtain ⟨q, mem, eq⟩ := known unresolved ⟨by simpa using empty, exists_⟩
    exact ⟨some q, mem, by simp [eq.ordered]⟩
  · simp [exists_]

end Kernel.ReferenceSelection
