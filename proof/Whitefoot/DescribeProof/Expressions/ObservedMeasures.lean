module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.StateProof.Beside

/-!
# The measure a contract names (part L8, #2181)

A contract can name the measure of a place and nothing else of it, as `reads(r^.len)`
does. The version of the parameter's referent then has the measure the store has at the
place (`State.measureKnown`), and its other parts may differ. `along_walk` follows an
observation down to the place, and `measure_version_at` and `measure_version_slot`
compare the measures there as `version_at` and `version_slot` compare whole values.
-/

@[expose] public section


namespace Kernel

namespace StateProof

open Growing

variable {σ : StateSetting}

/-! ## An observation that goes on below a path -/

/-- An observation along a path that goes on with `t` begins at or below the place it
starts from, as `t` does. -/
theorem along_head {idx i : String → Option Int} {o t : ObservationPath} {path : SPath} (along : Along idx o path)
    (headed : ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∃ part rest, observePath σ i t base ty w false = part :: rest ∧ base <+: part.path) :
    ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∃ part rest, observePath σ i (o ++ t) base ty w false = part :: rest ∧ base <+: part.path := by
  induction along with
  | nil => exact headed
  | @cons s p o path step _ ih =>
    intro base ty w
    rw [List.cons_append]
    cases s <;> cases p <;> simp only [SameStep] at step
    · next f _ =>
      cases field : σ.field ty f with
      | none =>
        refine ⟨absentPart base, [], ?_, List.prefix_refl _⟩
        rw [observePath]
        simp only [field]
        rfl
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [observe_field i f _ base ty el k w field]
        split
        · obtain ⟨part, rest, is_, below⟩ := ih (base ++ [k]) el (w.bind fun x => x.at? [k])
          exact ⟨part, rest, is_, (List.prefix_append base [k]).trans below⟩
        · exact ⟨_, _, rfl, List.prefix_refl _⟩
    · next u f _ _ =>
      cases variants : σ.variants ty with
      | none =>
        refine ⟨{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat }, [], ?_, List.prefix_refl base⟩
        rw [observePath]
        simp only [variants]
        rfl
      | some vs =>
        cases field : σ.payloadField ty u f with
        | none =>
          refine ⟨{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat }, [], ?_, List.prefix_refl base⟩
          rw [observePath]
          simp only [variants, field]
          rfl
        | some r =>
          obtain ⟨k, el⟩ := r
          exact ⟨_, _, observe_payload i u f _ base ty el k vs w variants field, List.prefix_refl _⟩
    · next z _ =>
      cases w with
      | none => exact ⟨_, _, observe_index_none i z _ base ty false, List.prefix_refl _⟩
      | some a =>
        cases element : σ.element ty with
        | none =>
          refine ⟨absentPart base, [], ?_, List.prefix_refl _⟩
          rw [observePath]
          simp only [element]
          rfl
        | some el =>
          rw [observe_index i z _ base ty el a element]
          unfold slotWords
          cases layoutPaths σ ty a (.slot z) with
          | cons p ps => exact ⟨_, _, rfl, List.prefix_append _ _⟩
          | nil =>
            rw [List.map_nil, List.nil_append]
            split
            · exact ⟨_, _, rfl, List.prefix_refl _⟩
            · exact ⟨_, _, rfl, List.prefix_refl _⟩
    · exact ⟨_, _, observe_missing i _ base ty w false, List.prefix_refl _⟩

/-- Where two contents have one observation along a path that goes on with `t`, each part
of it typed, and the path leads to a value in the first, it leads to the same place in
the second, and the observations of `t` there are one. -/
theorem along_walk {idx i : String → Option Int} {o t : ObservationPath} {path : SPath} (along : Along idx o path)
    (headed : ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∃ part rest, observePath σ i t base ty w false = part :: rest ∧ base <+: part.path)
    {ty' : σ.Ty} {u : Owned}
    (present : ∀ base, observePath σ i t base ty' (some u) false ≠ observePath σ i t base ty' none false) :
    ∀ (base : Path) (ty : σ.Ty) (W : Owned) (W' : Option Owned) (q : Path),
      observePath σ i (o ++ t) base ty (some W) false = observePath σ i (o ++ t) base ty W' false →
      (∀ part ∈ observePath σ i (o ++ t) base ty (some W) false, part.typed = true) →
      walkPath σ idx W ty path = some (q, ty') → W.at? q = some u →
      ∃ V x, W' = some V ∧ walkPath σ idx V ty path = some (q, ty') ∧ V.at? q = some x ∧
        observePath σ i t (base ++ q) ty' (some u) false = observePath σ i t (base ++ q) ty' (some x) false := by
  induction along with
  | nil =>
    intro base ty W W' q same _ walk part
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    obtain ⟨rfl, rfl⟩ := walk
    have whole : W = u := by simpa [Owned.at?] using part
    subst whole
    rw [List.nil_append] at same
    cases W' with
    | none => exact absurd same (present base)
    | some V => exact ⟨V, V, rfl, rfl, by simp [Owned.at?], by rw [List.append_nil]; exact same⟩
  | @cons s p o path step below ih =>
    intro base ty W W' q same typed walk part
    rw [List.cons_append] at same typed
    cases s <;> cases p <;> simp only [SameStep] at step
    · next f _ =>
      subst step
      simp only [walkPath] at walk
      cases field : σ.field ty f with
      | none => rw [field] at walk; cases walk
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [field] at walk
        dsimp only at walk
        rw [observe_field i f _ base ty el k _ field] at same typed
        rw [observe_field i f _ base ty el k _ field] at same
        simp only [Option.isSome_some, ite_true, Option.bind_some] at same typed
        cases here : W.at? [k] with
        | none =>
          rw [here] at walk
          dsimp only at walk
          split at walk
          · cases walk
            rw [here] at part
            cases part
          · cases walk
        | some w1 =>
          rw [here] at walk same typed
          obtain ⟨⟨q1, t1⟩, walk1, eq⟩ := Option.map_eq_some_iff.1 walk
          cases eq
          rw [at_cons, here] at part
          cases W' with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at same
            obtain ⟨one, rest, is_, inside⟩ := along_head below headed (base ++ [k]) el (some w1)
            rw [is_] at same
            rw [(List.cons.inj same).1] at inside
            exact absurd inside (not_below base k [])
          | some V =>
            simp only [Option.isSome_some, ite_true, Option.bind_some] at same
            obtain ⟨V1, x, there, walkV, partV, alike⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 same typed walk1 part
            refine ⟨V, x, rfl, ?_, ?_, ?_⟩
            · simp only [walkPath, field, there, walkV, Option.map_some]
            · rw [at_cons, there]
              exact partV
            · rw [List.append_assoc] at alike
              exact alike
    · next vn f _ _ =>
      obtain ⟨rfl, rfl⟩ := step
      simp only [walkPath] at walk
      cases variants : σ.variants ty with
      | none => rw [variants] at walk; cases walk
      | some vs =>
        cases field : σ.payloadField ty vn f with
        | none => rw [variants, field] at walk; cases walk
        | some r =>
          obtain ⟨k, el⟩ := r
          rw [variants, field] at walk
          dsimp only at walk
          rw [observe_payload i vn f _ base ty el k vs _ variants field] at same typed
          rw [observe_payload i vn f _ base ty el k vs _ variants field] at same
          obtain ⟨head, tail⟩ := List.cons.inj same
          have number : ((some W).bind Owned.tag?).map Int.ofNat = (W'.bind Owned.tag?).map Int.ofNat :=
            congrArg ObservedPart.number head
          simp only [Option.bind_some] at number tail typed
          cases chosen : (W.tag?.isSome && indexIn vn vs == W.tag?) with
          | false => rw [chosen] at walk; cases walk
          | true =>
            rw [chosen] at walk tail typed
            simp only [ite_true] at walk tail typed
            obtain ⟨n, tag⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 chosen).1
            have tags : W'.bind Owned.tag? = W.tag? := by
              rw [tag] at number ⊢
              cases other : W'.bind Owned.tag? with
              | none => rw [other] at number; cases number
              | some n' =>
                rw [other] at number
                simp only [Option.map_some, Option.some.injEq] at number
                rw [Int.ofNat.inj number]
            cases W' with
            | none => rw [tag] at tags; cases tags
            | some V =>
              simp only [Option.bind_some] at tags tail
              rw [tags, chosen] at tail
              simp only [ite_true] at tail
              cases here : W.at? [k] with
              | none =>
                rw [here] at walk
                dsimp only at walk
                split at walk
                · cases walk
                  rw [here] at part
                  cases part
                · cases walk
              | some w1 =>
                rw [here] at walk tail typed
                obtain ⟨⟨q1, t1⟩, walk1, eq⟩ := Option.map_eq_some_iff.1 walk
                cases eq
                rw [at_cons, here] at part
                obtain ⟨V1, x, there, walkV, partV, alike⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 tail
                  (fun one inside => typed one (List.mem_cons_of_mem _ inside)) walk1 part
                refine ⟨V, x, rfl, ?_, ?_, ?_⟩
                · simp only [walkPath, variants, field, tags, chosen, ite_true, there, walkV, Option.map_some]
                · rw [at_cons, there]
                  exact partV
                · rw [List.append_assoc] at alike
                  exact alike
    · next z x =>
      simp only [walkPath] at walk
      cases element : σ.element ty with
      | none => rw [element] at walk; cases walk
      | some el =>
        rw [element, step] at walk
        dsimp only at walk
        cases slot : σ.slot ty W z with
        | none => rw [slot] at walk; cases walk
        | some k =>
          rw [slot] at walk
          dsimp only at walk
          rw [observe_index i z _ base ty el W element, slot] at same typed
          dsimp only at same typed
          cases W' with
          | none =>
            rw [observe_index_none] at same
            have both := words_split _ [] (slotWords_descriptor base ty W z) (fun _ h => nomatch h) rfl rfl
              (same.trans (List.nil_append _).symm)
            exact nomatch congrArg ObservedPart.number both.1
          | some V =>
            rw [observe_index i z _ base ty el V element] at same
            cases slot' : σ.slot ty V z with
            | none =>
              rw [slot'] at same
              have both := words_split _ _ (slotWords_descriptor base ty W z) (slotWords_descriptor base ty V z)
                rfl rfl same
              exact nomatch congrArg ObservedPart.number both.1
            | some k' =>
              rw [slot'] at same
              obtain ⟨mark, tail⟩ := words_split _ _ (slotWords_descriptor base ty W z)
                (slotWords_descriptor base ty V z) rfl rfl same
              have one : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number mark))
              subst one
              cases here : W.at? (σ.toRelSetting.slotPath ty k) with
              | none =>
                rw [here] at walk
                dsimp only at walk
                split at walk
                · cases walk
                  rw [here] at part
                  cases part
                · cases walk
              | some w1 =>
                rw [here] at walk tail typed
                obtain ⟨⟨q1, t1⟩, walk1, eq⟩ := Option.map_eq_some_iff.1 walk
                cases eq
                rw [rel_at?_append, here] at part
                obtain ⟨V1, x', there, walkV, partV, alike⟩ := ih (base ++ σ.toRelSetting.slotPath ty k) el w1 _ q1 tail
                  (fun one inside => typed one (List.mem_append_right _ (List.mem_cons_of_mem _ inside))) walk1 part
                refine ⟨V, x', rfl, ?_, ?_, ?_⟩
                · simp only [walkPath, element, step, slot', there, walkV, Option.map_some]
                · rw [rel_at?_append, there]
                  exact partV
                · rw [List.append_assoc] at alike
                  exact alike
    · rw [observe_missing] at typed
      exact nomatch typed _ List.mem_cons_self

/-! ## The observation of a measure -/

theorem measure_headed (i : String → Option Int) (m : String) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    ∃ part rest, observePath σ i [.measure m] base ty w false = part :: rest ∧ base <+: part.path := by
  rw [step_measure]
  cases words : layoutWords σ false base ty w (.measure m) with
  | nil => exact ⟨_, _, rfl, List.prefix_append _ _⟩
  | cons part rest =>
    refine ⟨part, _, rfl, ?_⟩
    have inside : part ∈ layoutWords σ false base ty w (.measure m) := by
      rw [words]
      exact List.mem_cons_self
    unfold layoutWords at inside
    cases w with
    | none => cases inside
    | some a =>
      simp only [Bool.false_eq_true, ite_false] at inside
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 inside
      exact List.prefix_append _ _

/-- Two contents whose observations of a measure are one have one measure. -/
theorem measure_observed {i : String → Option Int} {m : String} {base : Path} {ty : σ.Ty} {w w' : Option Owned}
    (same : observePath σ i [.measure m] base ty w false = observePath σ i [.measure m] base ty w' false) :
    w.bind (σ.measure ty m) = w'.bind (σ.measure ty m) := by
  rw [step_measure, step_measure] at same
  have last := congrArg (fun l => (l.getLast?).map ObservedPart.number) same
  simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some, Option.some.injEq]
    using last

/-- What a contract's measure of a path is observed along: a region that goes down the
path and ends at the measure. -/
theorem measureKnown_along {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (agrees : IndexAgrees st eval idx) {root m : String} {path : SPath} {d : FormalReads}
    (formal : st.formal? root = some d) (known : st.measureKnown root path m = true) :
    ∃ o, o ++ [.measure m] ∈ d.regions σ eval false ∧ Along idx o path := by
  have row : ∀ (r p : SPath), r.length = p.length → st.rowCovers r p = true →
      Along idx (r.map fun s => match s with
        | .field f => ObservationStep.field f
        | .payload v f => .payload v f
        | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing) p := by
    intro r
    induction r with
    | nil =>
      intro p long _
      cases p with
      | nil => exact .nil
      | cons _ _ => cases long
    | cons s r ih =>
      intro p long covers
      cases p with
      | nil => cases long
      | cons t p =>
        have short : r.length = p.length := by simpa using long
        rw [List.map_cons]
        cases s with
        | index x =>
          cases t with
          | index y =>
            simp only [State.rowCovers, Bool.and_eq_true] at covers
            exact .cons (sameStep_position agrees covers.1) (ih p short covers.2)
          | field _ => simp [State.rowCovers] at covers
          | payload _ _ => simp [State.rowCovers] at covers
        | field f =>
          simp only [State.rowCovers, Bool.and_eq_true, beq_iff_eq] at covers
          obtain ⟨rfl, covers⟩ := covers
          exact .cons rfl (ih p short covers)
        | payload v f =>
          simp only [State.rowCovers, Bool.and_eq_true, beq_iff_eq] at covers
          obtain ⟨rfl, covers⟩ := covers
          exact .cons ⟨rfl, rfl⟩ (ih p short covers)
  have clause : ∀ (req : Bool) (u : ReadUse), (u.selection == some false && (match u.term with
      | .measure t k => k == m && st.pathNames (u.keepPosition σ d req) path t
      | _ => false)) = true → (false || u.selection == some false) = true ∧
        ∃ o, u.region σ d req eval = o ++ [.measure m] ∧ Along idx o path := by
    intro req u names
    rw [Bool.and_eq_true] at names
    obtain ⟨selection, names⟩ := names
    refine ⟨by rw [selection]; rfl, ?_⟩
    split at names
    · next t k term =>
      simp only [Bool.and_eq_true, beq_iff_eq] at names
      obtain ⟨rfl, names⟩ := names
      have along := matches_along agrees (kept := u.keepPosition σ d req) path.reverse t names
      rw [List.reverse_reverse] at along
      refine ⟨_, ?_, along⟩
      unfold ReadUse.region
      rw [term]
      rfl
    · cases names
  unfold State.measureKnown at known
  rw [formal] at known
  dsimp only at known
  rcases Bool.or_eq_true_iff.1 known with known | known
  · obtain ⟨r, listed, names⟩ := List.any_eq_true.1 known
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at names
    obtain ⟨⟨⟨selection, suffix⟩, long⟩, covers⟩ := names
    refine ⟨_, ?_, row r.path path long covers⟩
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨r, listed, ?_⟩))
    unfold RowRegion.region
    rw [selection, suffix]
    dsimp only
    rw [List.map_nil, List.append_nil]
    rfl
  · rcases Bool.or_eq_true_iff.1 known with known | known
    · obtain ⟨u, listed, names⟩ := List.any_eq_true.1 known
      obtain ⟨current, o, is_, along⟩ := clause true u names
      refine ⟨o, ?_, along⟩
      rw [← is_]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨listed, current⟩)))
    · obtain ⟨u, listed, names⟩ := List.any_eq_true.1 known
      obtain ⟨current, o, is_, along⟩ := clause false u names
      refine ⟨o, ?_, along⟩
      rw [← is_]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨listed, current⟩))

/-- Whether a contract names a measure at a path does not turn on which of two names of
one value a subscript has. -/
theorem measureKnown_canonical {st : State σ} {root m : String} {path : SPath}
    (fixed : ∀ y ∈ path.subscripts, st.canon (st.canon y) = st.canon y) :
    st.measureKnown root (path.canonical st.canon) m = st.measureKnown root path m := by
  have each : ∀ y ∈ path.subscripts, ∀ e, st.positionMatches (st.canon y) e = st.positionMatches y e :=
    fun y inside => positionMatches_congr (by rw [fixed y inside])
  have rows : ∀ row, st.rowCovers row (path.canonical st.canon) = st.rowCovers row path :=
    fun row => rowCovers_congr row path each
  have long : (path.canonical st.canon).length = path.length := List.length_map _
  have names : ∀ kept e, st.pathNames kept (path.canonical st.canon) e = st.pathNames kept path e := by
    intro kept e
    have back : (path.canonical st.canon).reverse = SPath.canonical path.reverse st.canon := List.map_reverse.symm
    unfold State.pathNames
    rw [back]
    refine matchesSteps_congr _ e fun y inside => each y ?_
    unfold SPath.subscripts at inside ⊢
    rw [List.mem_filterMap] at inside ⊢
    obtain ⟨step, listed, is_⟩ := inside
    exact ⟨step, List.mem_reverse.1 listed, is_⟩
  unfold State.measureKnown
  cases st.formal? root with
  | none => rfl
  | some d => simp only [rows, long, names]

/-- Where two contents are observed alike along a path that ends at a measure, the path
leads to one place in both, and the values there have one measure. -/
theorem measure_walk {idx i : String → Option Int} {o : ObservationPath} {m : String} {path : SPath}
    (along : Along idx o path) {base : Path} {ty ty' : σ.Ty} {W u : Owned} {W' : Option Owned} {q : Path} {z : Int}
    (same : observePath σ i (o ++ [.measure m]) base ty (some W) false =
      observePath σ i (o ++ [.measure m]) base ty W' false)
    (typed : ∀ part ∈ observePath σ i (o ++ [.measure m]) base ty (some W) false, part.typed = true)
    (walk : walkPath σ idx W ty path = some (q, ty')) (part : W.at? q = some u) (value : σ.measure ty' m u = some z) :
    ∃ V x, W' = some V ∧ walkPath σ idx V ty path = some (q, ty') ∧ V.at? q = some x ∧
      σ.measure ty' m x = some z := by
  obtain ⟨V, x, there, walkV, partV, alike⟩ := along_walk along (measure_headed i m) (ty' := ty') (u := u)
    (fun base eq => by
      have eq := measure_observed eq
      rw [Option.bind_some, value] at eq
      cases eq) base ty W W' q same typed walk part
  have alike := measure_observed alike
  rw [Option.bind_some, Option.bind_some, value] at alike
  exact ⟨V, x, there, walkV, partV, alike.symm⟩

/-- The version of the root has a content of its type where it has one, and that of a
range parameter's referent a list of values of the element type. A parameter that ended
can have a version of another type, so this is asked of the one root read. -/
def VersionTyped (st : State σ) (v : SValuation) (root : String) : Prop :=
  ∀ ver ty, st.rootVer root = some ver → st.tyOf ver = some ty →
    ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf root).isSome

/-- Agreement at the observed number needs no typing premise for the
whole version. The observation may describe only the measure. -/
theorem measure_number_at {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    {entry S : Store} {root ver m : String} {p q : Place} {ks : List Place} {path : SPath} {base ty : σ.Ty} {u : Owned}
    {z : Int} (holds : VersionOf st (evalAll σ v st) entry S root ver p false) (typed : st.tyOf ver = some base)
    (plain : st.projectionOf root = none)
    (known : st.measureKnown root path m = true) (fixed : ∀ y ∈ path.subscripts, st.canon y = y)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) base (.ref p ks) path = some q)
    (owned : ownedAt S q = some u) (pathType : pathTy σ base path = some ty) (value : σ.measure ty m u = some z) :
    ∃ V r x, contentValue (evalAll σ v st) ver = some V ∧
      walkPath σ (contentIndex (evalAll σ v st)) V base path = some (r, ty) ∧ V.at? r = some x ∧
      σ.measure ty m x = some z := by
  obtain ⟨W, r, ty', stored, _, walk, part⟩ := selected_ref selected owned
  have is_ : ty' = ty := Option.some.inj ((Writes.walk_type walk).symm.trans pathType)
  subst is_
  rcases version_below holds typed plain with whole | ⟨_, d, formal, alike⟩
  · exact ⟨W, r, u, whole.trans stored, walk, part, value⟩
  · obtain ⟨o, listed, along⟩ := measureKnown_along (matchIndex_agrees st st entry (evalAll σ v st) d) formal known
    obtain ⟨same, each⟩ := alike _ listed
    rw [stored] at same each
    have index : ∀ y ∈ path.subscripts,
        contentIndex (evalAll σ v st) y = matchIndex st (evalAll σ v st) y := by
      intro y inside
      obtain ⟨k, is_⟩ := walk_indexed _ W base _ walk y inside
      rw [is_, matchIndex_of_content well (fixed y inside) rfl is_]
    rw [walkPath_congr W base _ index] at walk
    obtain ⟨V, x, there, walkV, partV, same⟩ := measure_walk along same each walk part value
    refine ⟨V, r, x, there, ?_, partV, same⟩
    rw [walkPath_congr V base _ index]
    exact walkV

/-- `version_at` for a place whose measure alone the state knows: the version has at the
place a value of the place's type with the measure of what the store has there. -/
theorem measure_version_at (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    {entry S : Store} {root ver m : String} {p q : Place} {ks : List Place} {path : SPath} {base ty : σ.Ty} {u : Owned}
    {z : Int} (holds : VersionOf st (evalAll σ v st) entry S root ver p false) (typed : st.tyOf ver = some base)
    (based : ReadBase σ base (contentValue (evalAll σ v st) ver) false) (plain : st.projectionOf root = none)
    (known : st.measureKnown root path m = true) (fixed : ∀ y ∈ path.subscripts, st.canon y = y)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) base (.ref p ks) path = some q)
    (owned : ownedAt S q = some u) (pathType : pathTy σ base path = some ty) (value : σ.measure ty m u = some z) :
    ∃ V r x, contentValue (evalAll σ v st) ver = some V ∧
      walkPath σ (contentIndex (evalAll σ v st)) V base path = some (r, ty) ∧ V.at? r = some x ∧ σ.typed x ty = true ∧
      σ.measure ty m x = some z := by
  obtain ⟨V, r, x, there, walkV, partV, same⟩ :=
    measure_number_at well holds typed plain known fixed selected owned pathType value
  exact ⟨V, r, x, there, walkV, partV, laws.parts _ _ _ _ _ _ _ (based V there) walkV partV, same⟩

/-- A projected measure agrees numerically even when only the actual
observation is typed. A typed projection additionally gives a typed part. -/
theorem measure_number_slot {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    {entry S : Store} {root ver m : String} {p q : Place} {parent : Held} {path : SPath} {base ty : σ.Ty} {u : Owned}
    {z : Int} {d : FormalReads} {refTy : Option σ.Ty} {at0 : Option Place}
    (holds : VersionOf st (evalAll σ v st) entry S root ver p false) (typed : st.tyOf ver = some base)
    (formal : st.formal? root = some d)
    (mode : d.mode.isSome = true) (known : st.measureKnown root path m = true)
    (fixed : ∀ y ∈ path.subscripts, st.canon y = y) (content : contentIn (evalAll σ v st) d.capture = some parent)
    (refers : refTy.bind σ.referent = some base)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) base parent path = some q)
    (owned : ownedAt S q = some u) (pathType : pathTy σ base path = some ty) (value : σ.measure ty m u = some z) :
    ∃ V r x, contentValue (evalAll σ v st) ver = some V ∧
      (⟨root, d.capture, some d.capture, []⟩ : RangeSource).address σ (contentIndex (evalAll σ v st)) at0 (some parent)
        (some parent) refTy (some V) path = some (q, r) ∧ V.at? r = some x ∧ σ.measure ty m x = some z ∧
      (StateLaws σ → ReadBase σ base (contentValue (evalAll σ v st) ver) true → σ.typed x ty = true) := by
  obtain ⟨keyed, es, ks, el, V, content', _, element, there, alike⟩ := versionOf_projected holds formal mode typed
  rw [content] at content'
  cases content'
  obtain ⟨y, rest, n, el', q0, c, r, ty', rfl, index, positive, element', slot, stored, walk, part, rfl⟩ :=
    selected_range selected owned
  rw [element] at element'
  cases element'
  have is_ : ty' = ty := by
    simp only [pathTy, element, Option.bind_some] at pathType
    exact Option.some.inj ((Writes.walk_type walk).symm.trans pathType)
  subst is_
  have first : (projectRange S es).at? [n.toNat] = some c := by
    rw [projectRange_get, slot]
    exact stored
  obtain ⟨c', x, there', walkV, partV, same⟩ : ∃ c' x, V.at? [n.toNat] = some c' ∧
      walkPath σ (contentIndex (evalAll σ v st)) c' el rest = some (r, ty') ∧ c'.at? r = some x ∧
      σ.measure ty' m x = some z := by
    rcases alike with rfl | ⟨_, alike⟩
    · exact ⟨c, u, first, walk, part, value⟩
    · obtain ⟨o, listed, along⟩ := measureKnown_along (matchIndex_agrees st st entry (evalAll σ v st) d) formal known
      obtain ⟨same, each⟩ := alike _ listed
      have index' : ∀ y' ∈ SPath.subscripts rest,
          contentIndex (evalAll σ v st) y' = matchIndex st (evalAll σ v st) y' := by
        intro y' inside
        obtain ⟨k, is_⟩ := walk_indexed _ c el _ walk y' inside
        rw [is_, matchIndex_of_content well (fixed y' (List.mem_cons_of_mem _ inside)) rfl is_]
      have here := matchIndex_of_content well (fixed y List.mem_cons_self) rfl index
      rw [walkPath_congr c el rest index'] at walk
      have short : n.toNat < (projectRange S es).partCount := by
        rw [projectRange_count]
        rcases Nat.lt_or_ge n.toNat es.length with less | more
        · exact less
        · rw [List.getElem?_eq_none more] at slot
          cases slot
      cases along with
      | @cons s _ o rest' step down =>
        rw [List.cons_append] at same each
        cases s <;> simp only [SameStep] at step
        · rw [here] at step
          cases step
          rw [observe_slot _ n _ [] base el _ element, ite_eq_left ⟨positive, short⟩] at same each
          dsimp only at same each
          rw [observe_slot _ n _ [] base el V element] at same
          by_cases room : 0 ≤ n ∧ n.toNat < V.partCount
          · rw [ite_eq_left room] at same
            have tail := (List.cons.inj same).2
            rw [first] at tail each
            obtain ⟨c', x, there', walkV, partV, same⟩ := measure_walk down tail
              (fun one inside => each one (List.mem_cons_of_mem _ inside)) walk part value
            refine ⟨c', x, there', ?_, partV, same⟩
            rw [walkPath_congr c' el rest index']
            exact walkV
          · rw [ite_eq_right room] at same
            exact nomatch congrArg ObservedPart.number (List.cons.inj same).1
        · rw [observe_missing] at each
          exact nomatch each _ List.mem_cons_self
  refine ⟨V, [n.toNat] ++ r, x, there, address_of index positive slot (versionPath_projected rfl at0
    (versionOf_apart holds formal content) slot) refers element (fun _ => List.cons_ne_nil _ _) there' walkV, ?_, same, ?_⟩
  · rw [List.singleton_append, at_cons, there', Option.bind_some, partV]
  intro laws based
  have typed' : σ.typed c' el = true := by
    obtain ⟨el', V', element', is_, parts⟩ := based
    rw [element] at element'
    cases element'
    rw [there] at is_
    cases is_
    exact parts _ _ there'
  exact laws.parts _ _ _ _ _ _ _ typed' walkV partV

/-- `version_slot` for a place whose measure alone the state knows, below an element of a
range parameter. -/
theorem measure_version_slot (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    {entry S : Store} {root ver m : String} {p q : Place} {parent : Held} {path : SPath} {base ty : σ.Ty} {u : Owned}
    {z : Int} {d : FormalReads} {refTy : Option σ.Ty} {at0 : Option Place}
    (holds : VersionOf st (evalAll σ v st) entry S root ver p false) (typed : st.tyOf ver = some base)
    (based : ReadBase σ base (contentValue (evalAll σ v st) ver) true) (formal : st.formal? root = some d)
    (mode : d.mode.isSome = true) (known : st.measureKnown root path m = true)
    (fixed : ∀ y ∈ path.subscripts, st.canon y = y) (content : contentIn (evalAll σ v st) d.capture = some parent)
    (refers : refTy.bind σ.referent = some base)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) base parent path = some q)
    (owned : ownedAt S q = some u) (pathType : pathTy σ base path = some ty) (value : σ.measure ty m u = some z) :
    ∃ V r x, contentValue (evalAll σ v st) ver = some V ∧
      (⟨root, d.capture, some d.capture, []⟩ : RangeSource).address σ (contentIndex (evalAll σ v st)) at0 (some parent)
        (some parent) refTy (some V) path = some (q, r) ∧ V.at? r = some x ∧ σ.typed x ty = true ∧
      σ.measure ty m x = some z := by
  obtain ⟨V, r, x, there, address, part, same, fits⟩ :=
    measure_number_slot (at0 := at0) well holds typed formal mode known fixed content refers selected owned pathType value
  exact ⟨V, r, x, there, address, part, fits laws based, same⟩

end StateProof

end Kernel
