module

public import Whitefoot.DescribeProof.LedObservations

/-!
# Matching a named part to an observation (part L8, #2191)

Use a row entry with its original suffix, which may name a group.
For a quantified position, specialize the contract's observation to the
offsets of the walk. The suffix below the last relevant step can then
be left unread.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Frozen

variable {σ : StateSetting}

/-- What evaluating an offset and comparing it to an entry position give
at a step we have reached. No condition on unrelated offsets. -/
def Positions (idx : String → Option Int) (eval : Term → Option Int) (same : String → Term → Bool)
    (step : SStep) : Prop :=
  ∀ i, step = .index i → (idx i).isSome = true ∧
    ∀ t, same i t = true → SameStep idx (keptStep eval t) (.index i)

/-- One step either stays as written or is specialized to an offset
that has a value. In the second case a missing step in the original
observation would contradict its typing if the walk reached it. -/
theorem match_step {idx : String → Option Int} {eval : Term → Option Int} {same : String → Term → Bool}
    {step : SStep} {m : NamedStep} (wide : Bool) (fixed : wide = false → m ≠ .at none)
    (positions : Positions idx eval same step) (matches_ : m.meets same step = true) :
    ∃ r, SameStep idx r step ∧
      (wide = false → observedStep eval m = r) ∧
      (wide = true → r ≠ .missing ∧ ∀ a b, StepsLe a b → StepsLe (observedStep eval m :: a) (r :: b)) := by
  cases m with
  | field f =>
    cases step with
    | payload _ _ | index _ => cases matches_
    | field g =>
      exact ⟨.field f, beq_iff_eq.1 matches_, fun _ => rfl, fun _ => ⟨nofun, fun _ _ h => .field f h⟩⟩
  | payload v f =>
    cases step with
    | field _ | index _ => cases matches_
    | payload w g =>
      simp only [NamedStep.meets, Bool.and_eq_true, beq_iff_eq] at matches_
      exact ⟨.payload v f, matches_, fun _ => rfl, fun _ => ⟨nofun, fun _ _ h => .payload v f h⟩⟩
  | «at» t =>
    obtain ⟨i, rfl⟩ : ∃ i, step = .index i := by
      cases step with
      | field _ | payload _ _ => cases t <;> cases matches_
      | index i => exact ⟨i, rfl⟩
    obtain ⟨present, agrees⟩ := positions i rfl
    obtain ⟨z, at_⟩ := Option.isSome_iff_exists.1 present
    cases t with
    | none =>
      exact ⟨.index z, at_, fun no => (fixed no rfl).elim, fun _ => ⟨nofun, fun _ _ h => .every z h⟩⟩
    | some t =>
      have good := agrees t matches_
      cases wide with
      | false => exact ⟨_, good, fun _ => rfl, nofun⟩
      | true =>
        refine ⟨.index z, at_, nofun, fun _ => ⟨nofun, ?_⟩⟩
        intro a b rest
        change StepsLe (keptStep eval t :: a) _
        cases pos : keptStep eval t <;> rw [pos] at good <;> simp only [SameStep] at good
        · cases at_.symm.trans good
          exact .index z rest
        · exact .lost

/-- The same at the step the walk ends in, which a test of a variant names by the tag. -/
theorem match_last {idx : String → Option Int} {eval : Term → Option Int} {same : String → Term → Bool}
    {step : SStep} {m : NamedStep} (wide : Bool) (fixed : wide = false → m ≠ .at none)
    (positions : Positions idx eval same step) (matches_ : m.selects same step = true) :
    ∃ r, (SameStep idx r step ∨ TagStep r step) ∧
      (wide = false → observedStep eval m = r) ∧
      (wide = true → r ≠ .missing ∧ ∀ a b, StepsLe a b → StepsLe (observedStep eval m :: a) (r :: b)) := by
  rcases Bool.or_eq_true_iff.1 matches_ with meets | tag
  · obtain ⟨r, good, rest⟩ := match_step wide fixed positions meets
    exact ⟨r, .inl good, rest⟩
  · cases m with
    | field _ | «at» _ => cases tag
    | payload v f =>
      cases step with
      | field _ | index _ => cases tag
      | payload w g =>
        exact ⟨.payload v f, .inr (beq_iff_eq.1 tag), fun _ => rfl,
          fun _ => ⟨nofun, fun _ _ h => .payload v f h⟩⟩

/-- The exact observation or a specialization without missing steps up
to and including the part being compared. -/
def Matched (wide : Bool) (region o t : ObservationPath) : Prop :=
  (wide = false → region = o ++ t) ∧
    (wide = true → StepsLe region (o ++ t) ∧ .missing ∉ o ∧ t.head? ≠ some .missing)

theorem match_steps {idx : String → Option Int} {eval : Term → Option Int} {same : String → Term → Bool}
    {s : SStep} (wide : Bool) (last : Positions idx eval same s) :
    ∀ (front : SPath) (n : NamedPart) (tail : ObservationPath),
      (wide = false → .at none ∉ n.steps) → (n.whole = true → tail = []) →
      (∀ u ∈ front, Positions idx eval same u) → n.names same front s = true →
      ∃ o t, Spans idx t o front ∧ NamesNext idx s t ∧
        Matched wide (n.steps.map (observedStep eval) ++ tail) o t
  | front, ⟨[], whole⟩, tail, _, ends, _, names => by
    have whole_ : whole = true := by simpa [NamedPart.names] using names
    have nil : tail = [] := ends whole_
    subst tail
    exact ⟨[], [], .whole front rfl, True.intro, fun _ => rfl, fun _ => ⟨.nil, by simp, nofun⟩⟩
  | [], ⟨m :: ms, whole⟩, tail, fixed, _, _, names => by
    have selects : m.selects same s = true := by simpa [NamedPart.names] using names
    obtain ⟨r, good, eq, le⟩ := match_last (m := m) wide (fun no h => fixed no (List.mem_cons.2 (.inl h.symm))) last selects
    cases wide with
    | false =>
      refine ⟨[], r :: (ms.map (observedStep eval) ++ tail), .nil, good, ?_, nofun⟩
      intro _
      simp only [List.map_cons, List.cons_append, List.nil_append, eq rfl]
    | true =>
      obtain ⟨present, grow⟩ := le rfl
      refine ⟨[], [r, .missing], .nil, good, nofun, fun _ => ⟨?_, by simp, ?_⟩⟩
      · exact grow _ _ .missing
      · exact fun h => present (Option.some.inj h)
  | u :: front, ⟨m :: ms, whole⟩, tail, fixed, ends, positions, names => by
    have pair : m.meets same u = true ∧ (NamedPart.mk ms whole).names same front s = true := by
      by_cases lt : front.length < ms.length
      · simpa [NamedPart.names, lt, and_assoc] using names
      · simpa [NamedPart.names, lt, and_assoc, and_left_comm, and_comm] using names
    obtain ⟨r, good, eq, le⟩ := match_step (m := m) wide (fun no h => fixed no (List.mem_cons.2 (.inl h.symm)))
      (positions _ List.mem_cons_self) pair.1
    obtain ⟨o, t, span, next_, raw, narrowed⟩ := match_steps wide last front ⟨ms, whole⟩ tail
      (fun no h => fixed no (List.mem_cons_of_mem _ h)) ends
      (fun _ h => positions _ (List.mem_cons_of_mem _ h)) pair.2
    refine ⟨r :: o, t, .cons good span, next_, ?_, ?_⟩
    · intro no
      simp only [List.map_cons, List.cons_append]
      rw [eq no]
      exact congrArg (r :: ·) (raw no)
    · intro yes
      obtain ⟨present, grow⟩ := le yes
      obtain ⟨less, before, after⟩ := narrowed yes
      exact ⟨grow _ _ less, fun h => (List.mem_cons.1 h).elim (fun e => present e.symm) before, after⟩

theorem observed_plain (eval : Term → Option Int) (m : NamedStep) : Plain (observedStep eval m) = true := by
  cases m with
  | field _ | payload _ _ => rfl
  | «at» pos =>
    cases pos with
    | none => rfl
    | some t =>
      simp only [observedStep, keptStep]
      split
      · rfl
      · split <;> rfl

/-- Agreement at the precise step under consideration. Specialization
uses only the positions of this path, irrespective of the suffix. -/
theorem matched_region (laws : StateLaws σ) {idx i : String → Option Int} {eval : Term → Option Int}
    {same : String → Term → Bool} {s : SStep} {front : SPath} {n : NamedPart}
    {region : ObservationPath} {ty : σ.Ty} {x y : Option Owned} {projected : Bool}
    (observes : ObservesPart eval n region) (names : n.names same front s = true)
    (positions : ∀ u ∈ front, Positions idx eval same u) (last : Positions idx eval same s)
    (listed : Frozen.Listed σ i region [] ty x y projected) :
    ∃ o t j, Spans idx t o front ∧ NamesNext idx s t ∧
      ((.missing ∉ o ∧ t.head? ≠ some .missing) ∨
        ∀ p ∈ observePath σ j (o ++ t) [] ty x projected, p.typed = true) ∧
      observePath σ j (o ++ t) [] ty x projected = observePath σ j (o ++ t) [] ty y projected := by
  obtain ⟨tail, rfl, ends, noEvery | plain⟩ := observes
  · obtain ⟨o, t, span, next_, raw, _⟩ :=
      match_steps false last front n tail (fun _ => noEvery) ends positions names
    rw [raw rfl] at listed
    exact ⟨o, t, i, span, next_, .inr listed.2, listed.1⟩
  · obtain ⟨o, t, span, next_, _, narrowed⟩ :=
      match_steps true last front n tail nofun ends positions names
    obtain ⟨less, clean⟩ := narrowed rfl
    have all_ : ∀ r ∈ n.steps.map (observedStep eval) ++ tail, Plain r = true := by
      intro r member
      rcases List.mem_append.1 member with head | suffix
      · obtain ⟨m, _, rfl⟩ := List.mem_map.1 head
        exact observed_plain eval m
      · exact plain r suffix
    exact ⟨o, t, fun _ => none, span, next_, .inl clean,
      (Frozen.refine laws i less all_ [] ty x y projected listed).1⟩

/-- Evaluate each offset by its canonical name. This lets the proof
split the same path the symbolic judgment inspected. -/
def offsetAt (st : State σ) (v : SValuation) (i : String) : Option Int :=
  contentIndex (evalAll σ v st) (st.canon i)

/-- A literal or a read of an entry parameter can be compared by node
alone. Only the node of this particular offset has to survive between
the check and the cut. -/
theorem direct_index {st check : State σ} {v : SValuation} {i : String} {t : Term} {z : Int}
    (well : st.WellFormed = true) (entry : Store) (d : FormalReads)
    (node : check.node? (check.canon i) = st.node? (st.canon i))
    (offset : offsetAt st v i = some z) (same : check.positionMatches i t = true) :
    ∀ k, frozenIndex st entry (evalAll σ v st) d t = some k → offsetAt st v i = some k := by
  have canon : st.canon (st.canon i) = st.canon i := by
    cases h : contentIn (evalAll σ v st) (st.canon i) with
    | none => simp [offsetAt, contentIndex, contentValue, h] at offset
    | some c => exact Growing.canon_of_has well (Iterations.has_of_content h)
  have matched : st.positionMatches (st.canon i) t = true := by
    unfold State.positionMatches at same ⊢
    rw [canon, ← node]
    exact same
  intro k value
  have index := matchIndex_of_content (st := st) (v := v) well canon rfl offset
  exact offset.trans (index.symm.trans (matchIndex_agrees st st entry (evalAll σ v st) d _ _ matched k value))

theorem walk_canonical (st : State σ) (v : SValuation) :
    ∀ (path : SPath) (x : Owned) (ty : σ.Ty),
      walkPath σ (contentIndex (evalAll σ v st)) x ty (path.canonical st.canon) =
        walkPath σ (offsetAt st v) x ty path
  | [], _, _ => rfl
  | step :: rest, x, ty => by
    let s := match step with
      | .index i => SStep.index (st.canon i)
      | other => other
    have same : Writes.stepAt (contentIndex (evalAll σ v st)) s = Writes.stepAt (offsetAt st v) step := by
      unfold s
      cases step <;> rfl
    have empty : (SPath.canonical rest st.canon).isEmpty = rest.isEmpty := by cases rest <;> rfl
    change walkPath σ _ x ty (s :: SPath.canonical rest st.canon) = _
    rw [DescribeProof.ReferencesSelect.walk_cons, DescribeProof.ReferencesSelect.walk_cons, same]
    simp only [empty, walk_canonical st v rest]

/-- A match at the judgment's step selects the same part at the cut
once the compared positions have the indicated values there. -/
theorem part_from_region (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {d : FormalReads} {root ver : String} {ty el u : σ.Ty} {V W X x y : Owned} {q : Path}
    {first front : SPath} {s : SStep} {n : NamedPart} {same : String → Term → Bool}
    (covers : CoversUnder σ st a v) (formal : st.formal? root = some d)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (value : contentValue (evalAll σ v st) ver = some V)
    (capture : a.capture d = contentIn (evalAll σ v st) d.capture)
    (start : WalkStart st v a d ty V first el W X)
    (walkX : walkPath σ (offsetAt st v) X el front = some (q, u))
    (walkW : walkPath σ (offsetAt st v) W el front = some (q, u))
    (atX : X.at? q = some x) (atW : W.at? q = some y)
    (named : n ∈ d.namedParts σ) (names : n.names same (first ++ front) s = true)
    (positions : ∀ step ∈ first ++ front,
      Positions (offsetAt st v) (frozenIndex st a.entry (evalAll σ v st) d) same step)
    (last : Positions (offsetAt st v) (frozenIndex st a.entry (evalAll σ v st) d) same s) :
    PartAlike σ (offsetAt st v) u y x s := by
  obtain ⟨p, _, agrees⟩ := covers.2.2.2.1 (root, ver) (mem_of_lookup _ at_)
  dsimp only at agrees
  unfold RootAgreement at agrees
  rw [formal] at agrees
  obtain ⟨h, _, parts⟩ := Iterations.formalParts_of laws agrees
  cases typed.symm.trans parts.verTy
  obtain ⟨region, member, observes⟩ := named_region (frozenIndex st a.entry (evalAll σ v st) d) named
  obtain ⟨o, t, i, span, next_, clean, equal⟩ :=
    matched_region laws observes names positions last (region_agrees member parts.agree parts.typed)
  rw [value] at equal
  have held := capture.trans parts.capture
  cases start with
  | plain mode cap actual =>
    cases held.symm.trans cap
    rw [captureContents, actual, mode] at clean equal
    exact part_below span next_ clean equal walkX walkW atX atW
  | @run b es ks name z place el W X mode cap offset low picked element child actual =>
    cases held.symm.trans cap
    rw [captureContents, mode] at clean equal
    have inside : z.toNat < (projectRange a.store es).partCount := by
      rw [projectRange_count]
      exact (List.getElem?_eq_some_iff.1 picked).1
    have first_ : (projectRange a.store es).at? [z.toNat] = some X := by
      rw [projectRange_get, picked, Option.bind_some, actual]
    exact part_in_run span next_ clean equal element offset low inside first_ child walkX walkW atX atW

end Kernel.LedAlike
