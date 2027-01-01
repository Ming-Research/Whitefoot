module

public import Whitefoot.DescribeProof.HeldReferences.Header

/-!
# Comparing a header path with the prefix it describes

The summary records its own subscripts. Even without comparing their
values with the input's, two successful paths of the same shape that
cover one place end at the same location [STATE-5].
-/

@[expose] public section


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
    generalize (some c : Option String).bind (contentIn (evalAll σ w H)) = parent at past
    cases parent with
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
    exact .inl ((before d).trans past)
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

/-- A run's base anchors the path. For the slot condition we continue
from that base to each element. -/
theorem fixed_prefix (laws : StateLaws σ) {I H : State σ} {v w : SValuation} {s : Store}
    {old new : RefTarget} {p : Place} {ty t : σ.Ty} {parent g : Held} {P Q : SPath}
    (si : Stand σ I v old.root p ty parent) (sh : Stand σ H w new.root p ty parent)
    (proj : new.projection = H.projectionOf new.root)
    (capture : ∀ par way, new.capture ≠ .element par way)
    (path : old.path = P ++ Q) (shape : SamePath (fun _ => none) (fun _ => none) new.path P)
    (input : WayTo σ I v s old p ty parent t g) (output : WayTo σ H w s new p ty parent t g)
    (was : Fixed σ I v old g t) (counts : CountedPath σ H w new.path)
    (noLength : new.entriesLength = false) : Fixed σ H w new g t ∧ ∀ x ∈ anchors g, ∀ el r,
      pastAt σ H w new x = some (el, r) → pastAt σ I v old x = some (el, r) ∨
        (r ≠ [] ∧ (σ.element el = none ∨ (slotUnder σ el r).isSome = true)) := by
  obtain ⟨a, first, left⟩ := way_above si input
  obtain ⟨b, last, right⟩ := way_above sh output
  have prior : old.projection = I.projectionOf old.root ∨
      (old.path = [] ∧ (I.projectionOf old.root).isSome = true) :=
    was.proj.elim (fun h => .inr h.2) Or.inl
  refine ⟨⟨.inr proj, was.proper, was.apart, fun par way _ _ _ eq => (capture par way eq).elim, ?_, ?_, counts, noLength⟩,
    fun x mem el r past => past_prefix laws si sh proj prior path shape first last (left x mem) (right x mem) past⟩
  · intro base es ks eq e mem el r past
    subst g
    have over := (output.2.each e mem).1
    have l := covers_through (left base.toPlace List.mem_cons_self) over
    have h := covers_through (right base.toPlace List.mem_cons_self) over
    exact (past_prefix laws si sh proj prior path shape first last l h past).elim
      (was.slots base es ks rfl e mem el r) id
  · intro q ks eq el r past
    subst g
    exact (past_prefix laws si sh proj prior path shape first last (left q List.mem_cons_self)
      (right q List.mem_cons_self) past).elim (was.sunk q ks rfl el r) Or.inr

open StateProof.Growing StateProof.Extend ClauseReads

/-- A header's location describes a target that names no length of selected entries only
where it is none itself. -/
theorem describes_noLength {l : HeaderLoc} {tg : RefTarget} (fits : l.describes tg = true)
    (old : tg.entriesLength = false) : l.entriesLength = false := by
  refine Bool.eq_false_iff.2 fun marked => ?_
  have parts := marked
  simp only [HeaderLoc.entriesLength, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at parts
  obtain ⟨⟨⟨cover, _⟩, _⟩, steps⟩ := parts
  unfold HeaderLoc.describes at fits
  have rest := (Bool.and_eq_true_iff.1 fits).2
  by_cases plain : l.plain = true
  · unfold HeaderLoc.plain at plain
    rw [steps] at plain
    simp at plain
  · rw [ite_eq_right plain, cover, ite_eq_right Bool.false_ne_true] at rest
    have same := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 rest).2).1).1
    rw [marked, old] at same
    cases same

/-- The two paths begin at the same parent. In particular a projected
root still takes its elements from the capture made on entry. What is left of the path of
the place held, or of the array of the run, is that of the input, or starts with a slot. -/
theorem fixed_summary_anchors (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    {v w : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ I a v)
    (keeps : KeepsInputs E v w) (place : w.place = v.place)
    {l : HeaderLoc} {tg : RefTarget} (fits : l.describes tg = true)
    {P : Place → σ.Ty → Prop} {g : Held} {ty : σ.Ty} (old : Settled σ I v a.store P tg g ty)
    {r : String} (good : targetAt σ (headerSummaries E h) w a.store (h.target (headerBases E h) r l) g ty = true)
    (counts : CountedPath σ (headerSummaries E h) w (h.target (headerBases E h) r l).path) :
    Fixed σ (headerSummaries E h) w (h.target (headerBases E h) r l) g ty ∧ ∀ x ∈ anchors g, ∀ el q,
      pastAt σ (headerSummaries E h) w (h.target (headerBases E h) r l) x = some (el, q) →
      pastAt σ I v tg x = some (el, q) ∨ (q ≠ [] ∧ (σ.element el = none ∨ (slotUnder σ el q).isSome = true)) := by
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have bases := headerBases_made (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  obtain ⟨root, p1, p2, path, same, _⟩ := described_path
    (i := fun _ => none) (j := fun _ => none) fits (nameBase h r l.root) fun _ _ _ => rfl
  rw [← indexPath_named] at same
  let new := h.target (headerBases E h) r l
  have noLength : new.entriesLength = false := describes_noLength fits old.fixed.noLength
  have eq : new.root = tg.root := root
  have proj : new.projection = (headerSummaries E h).projectionOf new.root :=
    (HeaderArrived.projection_known A.wE bases.wf.wellFormed bases.rooted.known l.root).trans
      (HeaderArrived.projection_known A.wE wf made.rooted.known l.root).symm
  obtain ⟨p, ver, baseTy, parent, hp, hv, _, ht, hb, output⟩ := targetAt_open good noLength
  have heq : (headerSummaries E h).projectionOf new.root = I.projectionOf tg.root := by
    rw [eq, HeaderArrived.projection_known A.wI wf (made.rooted.known.trans A.known.symm)]
  obtain ⟨ev, t, he, et, st⟩ := summary_root laws A.wE formed hv
  have sameTy : baseTy = t := Option.some.inj (ht.symm.trans st)
  subst t
  obtain ⟨iv, hi, it⟩ := A.typed _ _ _ he et
  change I.rootVer new.root = some iv at hi
  change w.place new.root = some p at hp
  rw [eq] at hi
  have pi : v.place tg.root = some p := by rw [← eq, ← place]; exact hp
  have fromI : parentIn (evalAll σ v I) (I.projectionOf tg.root) p = some parent := by
    change parentIn _ ((headerSummaries E h).projectionOf new.root) p = some parent at hb
    rw [heq] at hb
    rw [HeaderArrived.projection_known A.wE A.wI A.known] at hb ⊢
    cases hc : E.projectionOf tg.root with
    | none => rw [hc] at hb; exact hb
    | some c =>
      rw [hc] at hb
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hc
      have has := has_of_isVal (wf_known A.wE _ (known_of_formal formal)).2
      exact (content_shared A.wE A.wI wf A.sub made.rooted.adds.nodes keeps has).symm.trans hb
  have si := stand_of cover pi hi it fromI
  have sh : Stand σ (headerSummaries E h) w new.root p baseTy parent := by
    refine ⟨hp, by rw [hv, Option.bind_some, st], hb, ?_⟩
    rw [heq]
    exact si.kind
  have input := (targetAt_iff (tg := tg) (h := g) (ty := ty) (s := a.store) pi hi (wf_rootVer A.wI _ (mem_of_lookup _ hi)) it fromI
    old.fixed.noLength).1 old.at_
  refine fixed_prefix laws si sh proj ?_ path same input output old.fixed counts noLength
  intro par way
  simp only [HeaderInfo.target]
  split <;> simp

theorem fixed_summary (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    {v w : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ I a v)
    (keeps : KeepsInputs E v w) (place : w.place = v.place)
    {l : HeaderLoc} {tg : RefTarget} (fits : l.describes tg = true)
    {P : Place → σ.Ty → Prop} {g : Held} {ty : σ.Ty} (old : Settled σ I v a.store P tg g ty)
    {r : String} (good : targetAt σ (headerSummaries E h) w a.store (h.target (headerBases E h) r l) g ty = true)
    (counts : CountedPath σ (headerSummaries E h) w (h.target (headerBases E h) r l).path) :
    Fixed σ (headerSummaries E h) w (h.target (headerBases E h) r l) g ty :=
  (fixed_summary_anchors laws A formed cover keeps place fits old good counts).1

variable {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}

/-- A summarized root reads the actual binding through its summary
value. Other roots retain the entering version or have no targets. -/
theorem tracked_summaries (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : Alive σ I v a P) (keeps : KeepsInputs E v w)
    (took : w.took = v.took) (place : w.place = v.place) (from_ : SummaryFrom σ E I h v w a)
    {r x : String} {p : Place} (mem : (r, x) ∈ (headerSummaries E h).roots)
    (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true) :
    Tracked σ (headerSummaries E h) w a.store P x := by
  cases hs : h.summaries.any (·.1 == r) with
  | false => exact tracked_unchanged laws A formed retained keeps took place al mem hs at_ valid
  | true =>
    obtain ⟨⟨r', ls⟩, hr, he⟩ := List.any_eq_true.1 hs
    have eq : r' = r := beq_iff_eq.1 he
    subst r'
    have wf := (headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)).wf.wellFormed
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done r ls hr
    have name : x = HeaderSummary.versionName h r := D.root (r, x) mem rfl
    subst x
    have content : contentIn (evalAll σ w (headerSummaries E h)) (HeaderSummary.versionName h r) =
        contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) :=
      node_content wf w (node?_mem D.version).1
    obtain ⟨q, g, hq, hg, value⟩ := HeaderSummary.summary_stored from_.1 hr
    obtain rfl := Option.some.inj (at_.symm.trans hq)
    intro held t ty actual typed ref _
    obtain rfl := Option.some.inj (actual.symm.trans (content.trans value))
    obtain ⟨l, _, tg, fits, old, selected, good, counts⟩ :=
      summary_pair laws A formed described from_ cover al hr mem at_ valid hg typed ref
    exact ⟨_, selected, settled_summary laws A formed keeps place fits old good
      (fixed_summary laws A formed cover keeps place fits old good counts)⟩

/-- A root used by a summary keeps its type through the binder, the
invariants and the measure reads. A counted binder can reuse the name
of a root only at the same type. -/
theorem header_target_root (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    {r x : String} {t : σ.Ty} (root : (headerSummaries E h).rootVer r = some x)
    (typed : (headerSummaries E h).tyOf x = some t) :
    ∃ z, (header σ derives E h).readMeasures.rootVer r = some z ∧
      (header σ derives E h).readMeasures.tyOf z = some t := by
  have H := headerReads laws derives wf formed
  have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 H.wf)
  have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 H.wf)).2
  have prior : ∃ z, (headerValues σ derives E h).rootVer r = some z ∧
      (headerValues σ derives E h).tyOf z = some t := by
    rcases Classical.em (∃ b, h.counted = some b ∧ r = b.root) with ⟨b, hc, eq⟩ | no
    · obtain ⟨tl, C, _, _, _, _, ok⟩ := H.counter b hc
      subst r
      obtain ⟨ev, u, he, hu, ht⟩ := summary_root laws wf formed root
      have same : u = tl := ok.root _ (HeaderBinder.type_of_version (wellFormed_iff.1 wf) he hu)
      exact ⟨b.ver, C.root, C.type.trans ((congrArg some same.symm).trans (ht.symm.trans typed))⟩
    · exact ⟨x, (H.roots r fun b hc eq => no ⟨b, hc, eq⟩).trans root,
        (tyOf_cases H.wfs H.wf H.sub (.inl (has_of_tyOf typed))).trans typed⟩
  obtain ⟨z, hz, ht⟩ := prior
  have q := quiet.trans more.quiet
  exact ⟨z, (q.rootVer r).trans hz,
    (tyOf_cases H.wf more.wf.wellFormed q.adds.nodes (.inl (has_of_tyOf ht))).trans ht⟩

/-- Both entering and returning to a loop preserve the unique selection
and the location facts of each live binding at the full header. -/
theorem tracked_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : Alive σ I v a P) (keeps : KeepsInputs E v w)
    (from_ : SummaryFrom σ E I h v w a) (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    {r x : String} {p : Place} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true) :
    Tracked σ (header σ derives E h).readMeasures w a.store P x := by
  intro g t ty actual typed ref known
  have old := header_reference_mem laws derives A formed own mem typed ref
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have tracked := tracked_summaries laws A formed described retained cover al keeps
    (after.1.trans cover.1.symm) (after.2.1.trans cover.2.1.symm) from_ old at_ valid
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
  exact tracked_move H.wfs final.wf final.sub
    (JoinCovered.formal_same H.wfs final.wf (final.known.trans H.knowns.symm))
    (fun _ _ => rfl) rfl (fun _ _ => rfl) has
    (fun _ _ _ _ _ _ _ hr ht => header_target_root laws derives A.wE formed hr ht)
    tracked g t ty actual typed ref known

end Kernel.DescribeProof.HeldReferences
