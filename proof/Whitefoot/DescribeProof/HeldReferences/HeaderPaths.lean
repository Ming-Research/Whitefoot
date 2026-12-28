import Whitefoot.DescribeProof.HeldReferences.Header

/-!
# Comparing a header path with the prefix it describes

The summary records its own subscripts. Even without comparing their
values with the input's, two successful paths of the same shape that
cover one place end at the same location [STATE-5].
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.SavedPaths

variable {σ : StateSetting} {i j : String → Option Int}

/-- A subscript tests the physical slot but does not change how much of
its path is consumed. Once both tests succeed the remainder is unique. -/
theorem after_same_shape {P Q : SPath} (shape : SamePath (fun _ => none) (fun _ => none) P Q)
    {ty : σ.Ty} {q : Path} {x y : σ.Ty × Path}
    (left : afterPath σ i ty P q = some x) (right : afterPath σ j ty Q q = some y) : x = y := by
  induction shape generalizing ty q with
  | nil => exact Option.some.inj (left.symm.trans right)
  | field f _ ih =>
    cases h : σ.field ty f with
    | none => simp [afterPath, h] at left
    | some pair =>
      obtain ⟨n, el⟩ := pair
      cases q with
      | nil => simp [afterPath, h] at left
      | cons k rest =>
        by_cases eq : n = k
        · simp only [afterPath, h, eq, ↓reduceIte] at left right
          exact ih left right
        · simp [afterPath, h, eq] at left
  | payload vn f _ ih =>
    cases h : σ.payloadField ty vn f with
    | none => simp [afterPath, h] at left
    | some pair =>
      obtain ⟨n, el⟩ := pair
      cases q with
      | nil => simp [afterPath, h] at left
      | cons k rest =>
        by_cases eq : n = k
        · simp only [afterPath, h, eq, ↓reduceIte] at left right
          exact ih left right
        · simp [afterPath, h, eq] at left
  | index _ _ ih =>
    cases he : σ.element ty with
    | none => simp [afterPath, he] at left
    | some el =>
      cases hk : slotUnder σ ty q with
      | none => simp [afterPath, he, hk] at left
      | some k =>
        simp only [afterPath, he, hk] at left right
        split at left
        · split at right
          · exact ih left right
          · cases right
        · cases left

theorem below_after (laws : StateLaws σ) {S : Store} {a b : Place} {ty : σ.Ty} {P : SPath}
    (selected : placeBelow σ S i a ty P = some b) :
    ∃ d t, b = ⟨a.root, a.path ++ d⟩ ∧ ∀ r, afterPath σ i ty P (d ++ r) = some (t, r) := by
  cases P with
  | nil =>
    have eq : a = b := Option.some.inj selected
    exact ⟨[], ty, by rw [← eq, List.append_nil], fun _ => rfl⟩
  | cons step rest =>
    unfold placeBelow at selected
    rw [show (step :: rest).isEmpty = false from rfl, ite_eq_right Bool.false_ne_true] at selected
    obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 selected
    obtain ⟨⟨d, t⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
    exact ⟨d, t, eq.symm, (afterPath_walk laws _ _ _ _ _ walk).2⟩

theorem below_same_shape (laws : StateLaws σ) {S : Store} {a b c q : Place} {ty : σ.Ty} {P Q : SPath}
    (shape : SamePath (fun _ => none) (fun _ => none) P Q)
    (left : placeBelow σ S i a ty P = some b) (right : placeBelow σ S j a ty Q = some c)
    (hb : b.covers q = true) (hc : c.covers q = true) : b = c := by
  obtain ⟨d, t, rfl, one⟩ := below_after laws left
  obtain ⟨e, u, rfl, two⟩ := below_after laws right
  obtain ⟨r, hr⟩ := covers_split hb
  obtain ⟨s, hs⟩ := covers_split hc
  have paths : (a.path ++ d) ++ r = (a.path ++ e) ++ s := congrArg Place.path (hr.symm.trans hs)
  rw [List.append_assoc, List.append_assoc] at paths
  have same := List.append_cancel_left paths
  have rest := one r
  rw [same] at rest
  have eq : r = s := congrArg Prod.snd (after_same_shape shape rest (two s))
  subst s
  rw [List.append_cancel_right same]

theorem selected_same_shape (laws : StateLaws σ) {S : Store} {g : Held} {b c q : Place} {ty : σ.Ty} {P Q : SPath}
    (apart : ∀ base es ks, g = .range base es ks → placesApart es = true)
    (shape : SamePath (fun _ => none) (fun _ => none) P Q)
    (left : selectedPlace σ S i ty g P = some b) (right : selectedPlace σ S j ty g Q = some c)
    (hb : b.covers q = true) (hc : c.covers q = true) : b = c := by
  cases g with
  | owned _ => simp [selectedPlace] at left
  | ref p ks =>
    rw [SavedPaths.selected_one] at left right
    exact below_same_shape laws shape left right hb hc
  | range base es ks =>
    cases shape with
    | nil => simp [selectedPlace] at left
    | field _ _ => simp [selectedPlace] at left
    | payload _ _ _ => simp [selectedPlace] at left
    | index _ tail =>
      obtain ⟨x, t, e, _, _, ht, he, first⟩ := selected_element _ _ _ _ _ _ _ _ left
      obtain ⟨y, u, f, _, _, hu, hf, second⟩ := selected_element _ _ _ _ _ _ _ _ right
      have slot := placesApart_index (apart base es ks rfl) he hf
        (covers_through (below_covers first) hb) (covers_through (below_covers second) hc)
      rw [slot] at he
      obtain rfl := Option.some.inj (ht.symm.trans hu)
      obtain rfl := Option.some.inj (he.symm.trans hf)
      exact below_same_shape laws tail first second hb hc

/-- Reading a suffix starts at the type and path left by the prefix. -/
theorem after_suffix (Q : SPath) : ∀ (P : SPath) (ty : σ.Ty) (d : Path),
    afterPath σ i ty (P ++ Q) d =
      (afterPath σ i ty P d).bind fun x => afterPath σ i x.1 Q x.2
  | [], _, _ => rfl
  | .field f :: rest, ty, d => by
    simp only [List.cons_append, afterPath]
    split
    · split
      · exact after_suffix Q rest _ _
      · rfl
    · rfl
  | .payload v f :: rest, ty, d => by
    simp only [List.cons_append, afterPath]
    split
    · split
      · exact after_suffix Q rest _ _
      · rfl
    · rfl
  | .index x :: rest, ty, d => by
    simp only [List.cons_append, afterPath]
    split
    · split
      · exact after_suffix Q rest _ _
      · rfl
    · rfl

theorem after_empty (ty : σ.Ty) (step : SStep) (Q : SPath) :
    afterPath σ i ty (step :: Q) [] = none := by
  cases step with
  | field f => cases hf : σ.field ty f <;> simp only [afterPath, hf]
  | payload v f => cases hf : σ.payloadField ty v f <;> simp only [afterPath, hf]
  | index x =>
    have empty : slotUnder σ ty [] = none := by
      unfold slotUnder
      split <;> simp
    cases he : σ.element ty <;> simp [afterPath, he, empty]

/-- A further step cannot select the very place from which it starts. -/
theorem below_strict (laws : StateLaws σ) {S : Store} {a b : Place} {ty : σ.Ty} {P Q : SPath} {step : SStep}
    (first : placeBelow σ S i a ty P = some b)
    (more : placeBelow σ S i a ty (P ++ step :: Q) = some b) : False := by
  obtain ⟨d, t, hd, one⟩ := below_after laws first
  obtain ⟨e, u, he, two⟩ := below_after laws more
  have eq : d = e := List.append_cancel_left (show a.path ++ d = a.path ++ e from
    congrArg Place.path (hd.symm.trans he))
  subst e
  have full := two []
  rw [after_suffix, one, Option.bind_some] at full
  have impossible : afterPath σ i t (step :: Q) [] = some (u, []) := full
  rw [after_empty] at impossible
  cases impossible

theorem selected_strict (laws : StateLaws σ) {S : Store} {b : Place} {g : Held} {ty : σ.Ty}
    {P Q : SPath} {step : SStep}
    (first : selectedPlace σ S i ty g P = some b)
    (more : selectedPlace σ S i ty g (P ++ step :: Q) = some b) : False := by
  cases g with
  | owned _ => simp [selectedPlace] at first
  | ref p ks =>
    rw [SavedPaths.selected_one] at first more
    exact below_strict laws first more
  | range base es ks =>
    cases P with
    | nil => simp [selectedPlace] at first
    | cons s rest =>
      cases s with
      | field _ => simp [selectedPlace] at first
      | payload _ _ => simp [selectedPlace] at first
      | index x =>
        rw [List.cons_append] at more
        obtain ⟨z, t, e, hz, _, ht, he, left⟩ := selected_element _ _ _ _ _ _ _ _ first
        obtain ⟨z', u, f, hz', _, hu, hf, right⟩ := selected_element _ _ _ _ _ _ _ _ more
        obtain rfl := Option.some.inj (hz.symm.trans hz')
        obtain rfl := Option.some.inj (ht.symm.trans hu)
        obtain rfl := Option.some.inj (he.symm.trans hf)
        exact below_strict laws left right

/-- For a target whose path actually selects a place, the physical
remainder is the path from that place to the descendant. -/
theorem past_selected (laws : StateLaws σ) {st : State σ} {v : SValuation} {s : Store}
    {tg : RefTarget} {p b : Place} {ty : σ.Ty} {g : Held}
    (stand : Stand σ st v tg.root p ty g) (proj : tg.projection = st.projectionOf tg.root)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v st)) ty g tg.path = some b) :
    ∃ t, pathTy σ ty tg.path = some t ∧ ∀ d, pastAt σ st v tg ⟨b.root, b.path ++ d⟩ = some (t, d) := by
  have src : SourceOf tg p (tg.projection.bind (contentIn (evalAll σ v st))) g := by
    have parent := stand.from_
    rcases stand.kind with ⟨none_, ks, eq⟩ | ⟨c, base, es, ks, some_, eq, _⟩
    · exact .inl ⟨proj.trans none_, ks, eq⟩
    · refine .inr ⟨c, base, es, ks, proj.trans some_, ?_, eq⟩
      rw [proj, some_]
      rw [some_, eq] at parent
      exact parent
  obtain ⟨t, ht, each⟩ := selected_past laws src sel
  refine ⟨t, ht, fun d => ?_⟩
  unfold pastAt
  rw [stand.place, stand.typed]
  exact each d

/-- An empty path on a projected root names the run, so it has no
physical remainder. Every other path used below a target selects an
actual place. -/
theorem selected_or_projected {st : State σ} {v : SValuation} {s : Store}
    {tg : RefTarget} {p b : Place} {ty : σ.Ty} {g : Held}
    (stand : Stand σ st v tg.root p ty g) (known : pathPlace σ st v s tg p ty g = some b) :
    selectedPlace σ s (contentIndex (evalAll σ v st)) ty g tg.path = some b ∨
      (tg.path = [] ∧ (st.projectionOf tg.root).isSome = true) := by
  unfold pathPlace at known
  split at known
  · next empty =>
    have nil := List.isEmpty_iff.1 empty
    rcases stand.kind with ⟨_, _, rfl⟩ | ⟨_, _, _, _, proj, _⟩
    · left
      rw [nil]
      exact known
    · exact .inr ⟨nil, by rw [proj]; rfl⟩
  · exact .inl known

/-- At equal depth the physical remainder is unchanged. If the header
stops earlier, the remainder is nonempty and starts in a slot whenever
the type at the stopping point has elements. -/
theorem past_prefix (laws : StateLaws σ) {I H : State σ} {v w : SValuation} {s : Store}
    {old new : RefTarget} {p a b q : Place} {ty : σ.Ty} {g : Held} {P Q : SPath}
    (si : Stand σ I v old.root p ty g) (sh : Stand σ H w new.root p ty g)
    (proj : new.projection = H.projectionOf new.root)
    (prior : old.projection = I.projectionOf old.root ∨
      (old.path = [] ∧ (I.projectionOf old.root).isSome = true))
    (path : old.path = P ++ Q) (shape : SamePath (fun _ => none) (fun _ => none) new.path P)
    (input : pathPlace σ I v s old p ty g = some a) (output : pathPlace σ H w s new p ty g = some b)
    (ha : a.covers q = true) (hb : b.covers q = true)
    {el : σ.Ty} {r : Path} (past : pastAt σ H w new q = some (el, r)) :
    pastAt σ I v old q = some (el, r) ∨
      (r ≠ [] ∧ (σ.element el = none ∨ (slotUnder σ el r).isSome = true)) := by
  have sel := (selected_or_projected sh output).resolve_right (by
    rintro ⟨nil, projected⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 projected
    unfold pastAt RefTarget.past RefTarget.start at past
    rw [proj, hc, nil] at past
    cases (some c : Option String).bind (contentIn (evalAll σ w H)) with
    | none => cases past
    | some val => cases val <;> cases past)
  have noRun : old.path = [] → (I.projectionOf old.root).isSome = true → False := by
    intro nil projected
    have empty := (List.append_eq_nil_iff.1 (path.symm.trans nil)).1
    have newNil := List.length_eq_zero_iff.mp ((same_length shape).trans (by rw [empty]; rfl))
    rw [newNil] at sel
    rcases si.kind with ⟨none_, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
    · rw [none_] at projected
      cases projected
    · cases sel
  have oldProj := prior.resolve_right fun h => noRun h.1 h.2
  have first := (selected_or_projected si input).resolve_right fun h => noRun h.1 h.2
  obtain ⟨t, ht, each⟩ := past_selected laws sh proj sel
  cases Q with
  | nil =>
    rw [List.append_nil] at path
    subst P
    have eq := selected_same_shape laws si.apart shape sel first hb ha
    subst b
    obtain ⟨u, hu, before⟩ := past_selected laws si oldProj first
    rw [same_pathTy shape, hu] at ht
    cases ht
    obtain ⟨d, rfl⟩ := covers_split ha
    rw [each] at past
    cases past
    exact .inl (before d)
  | cons step rest =>
    have nonempty : P ≠ [] ∨ ∃ y ks, g = .ref y ks := by
      by_cases e : P = []
      · have nil := List.length_eq_zero_iff.mp ((same_length shape).trans (by rw [e]; rfl))
        rw [nil] at sel
        rcases sh.kind with ⟨_, ks, eq⟩ | ⟨_, _, _, _, _, rfl, _⟩
        · exact .inr ⟨p, ks, eq⟩
        · cases sel
      · exact .inl e
    rw [path] at first
    obtain ⟨c, d, u, short, eq, hu, slot⟩ := selected_prefix laws nonempty first
    have under : c.covers a = true := by rw [eq]; exact covers_append _ _
    have same := selected_same_shape laws si.apart shape sel short hb (covers_through under ha)
    subst b
    have ne : d ≠ [] := by
      intro nil
      rw [nil, List.append_nil] at eq
      rw [eq] at first
      exact selected_strict laws short first
    rw [same_pathTy shape, hu] at ht
    cases ht
    subst a
    obtain ⟨e, rfl⟩ := covers_split ha
    have now := each (d ++ e)
    rw [← List.append_assoc] at now
    cases Option.some.inj (now.symm.trans past)
    exact .inr ⟨fun empty => ne (List.append_eq_nil_iff.1 empty).1, slot e⟩

end Kernel.DescribeProof.HeldReferences
