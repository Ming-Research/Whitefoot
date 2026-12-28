import Whitefoot.DescribeProof.Expressions.KnownMeasures
import Whitefoot.DescribeProof.Expressions.PartReads
import Whitefoot.DescribeProof.Expressions.TargetReads
import Whitefoot.ObligationProblem.ZoneProof
import Whitefoot.RelProofs
import Whitefoot.StateProof.Frozen

/-!
# One path in the version of a referent and in the store (part L8, #2191)

The version of a parameter's referent agrees with the store at what the contract names
alone, so a path can lead to one place in the version and to another in the store, or to
none. `walk_alike` says that it leads to one place in two values of one type where each
step takes one part of both (`PartAlike`). A field does. What makes another step do so
is one of three things:

- the subscript is of a type whose slot is the offset, and the offset is below the length
  of both (`slot_offset`);
- the enum has one variant (`payload_one`);
- the contract names the part, so what it observes of the two is the same
  (`subscript_named`, `payload_named`), or names a value the part lies in
  (`within_named`).

The lemmas speak of one state and one path and of no edge.
-/

namespace Kernel

namespace LedAlike

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-! ## The parts two values have -/

/-- A step takes one part, of one type, in two values of a type, or none in both. -/
def PartAlike (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (x y : Owned) (s : SStep) : Prop :=
  ((Writes.stepAt idx s).bind fun o => ObservationStep.part σ x ty o) =
    (Writes.stepAt idx s).bind fun o => ObservationStep.part σ y ty o

theorem PartAlike.refl {idx : String → Option Int} {ty : σ.Ty} (x : Owned) (s : SStep) : PartAlike σ idx ty x x s := rfl

theorem PartAlike.field {idx : String → Option Int} {ty : σ.Ty} (x y : Owned) (f : String) :
    PartAlike σ idx ty x y (.field f) := rfl

/-- Two values that hold one variant have one part at a payload step. -/
theorem PartAlike.payload {idx : String → Option Int} {ty : σ.Ty} {x y : Owned} (tag : x.tag? = y.tag?)
    (vn f : String) : PartAlike σ idx ty x y (.payload vn f) := by
  show ObservationStep.part σ x ty (.payload vn f) = ObservationStep.part σ y ty (.payload vn f)
  simp only [ObservationStep.part, tag]

/-- Two values in which the offset of a subscript selects one slot have one part there. -/
theorem PartAlike.index {idx : String → Option Int} {ty : σ.Ty} {x y : Owned} {i : String}
    (slot : ∀ z, idx i = some z → σ.slot ty x z = σ.slot ty y z) : PartAlike σ idx ty x y (.index i) := by
  unfold PartAlike
  rw [part_index, part_index]
  cases at_ : idx i with
  | none => rfl
  | some z => simp only [Option.bind_some, slot z at_]

/-! ## A walk in a value of its type -/

/-- A walk in a value of a type ends at a value of the type it leads to. -/
theorem walk_present (laws : StateLaws σ) {idx : String → Option Int} : ∀ {path : SPath} {w : Owned} {ty t : σ.Ty}
    {q : Path}, σ.typed w ty = true → walkPath σ idx w ty path = some (q, t) →
      ∃ u, w.at? q = some u ∧ σ.typed u t = true
  | [], w, ty, t, q, typed, walk => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    obtain ⟨rfl, rfl⟩ := walk
    exact ⟨w, by simp [Owned.at?], typed⟩
  | s :: path, w, ty, t, q, typed, walk => by
    obtain ⟨o, p, el, _, part, rest⟩ := walk_uncons walk
    obtain ⟨c, here⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el w o p typed part)
    have inner : σ.typed c el = true := ObligationProblem.part_typed laws typed part here
    rcases rest with ⟨c', r, here', walk', rfl⟩ | ⟨_, rfl, rfl⟩
    · rw [here] at here'
      cases here'
      obtain ⟨u, below, fits⟩ := walk_present laws inner walk'
      exact ⟨u, by rw [rel_at?_append, here]; exact below, fits⟩
    · exact ⟨c, here, inner⟩

/-- The version of a run with a selected slot is an aggregate. -/
theorem slot_clear {V : Owned} {i : Nat} (room : i < V.partCount) : V.unmapped [i] = true := by
  cases V <;> first | rfl | exact absurd room (Nat.not_lt_zero _)

/-- The last step of a nonempty walk selects a part of an aggregate, as
`placeAtPath` requires even where the value at the place is present. -/
theorem walk_inside (laws : StateLaws σ) {idx : String → Option Int} {path : SPath}
    {w : Owned} {ty t : σ.Ty} {q : Path} (typed : σ.typed w ty = true) (steps : path ≠ [])
    (walk : walkPath σ idx w ty path = some (q, t)) : w.partAt q = true := by
  induction path generalizing w ty t q with
  | nil => exact absurd rfl steps
  | cons s path ih =>
    obtain ⟨o, p, el, _, part, rest⟩ := walk_uncons walk
    have inside := laws.part_inside ty el w o p typed part
    rcases rest with ⟨c, r, here, tail, rfl⟩ | ⟨_, rfl, _⟩
    · by_cases empty : path = []
      · subst path
        simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at tail
        rw [← tail.1, List.append_nil]
        exact inside
      · have inner := ObligationProblem.part_typed laws typed part here
        exact FormsProof.partAt_below here (partAt_unmapped inside) (ih inner empty tail) (walk_ne_nil empty tail)
    · exact inside

/-- A path leads to one place in two values of one type, or to none in both, where each
of its steps takes one part of what the steps before it lead to. -/
theorem walk_alike (laws : StateLaws σ) {idx : String → Option Int} : ∀ {path : SPath} {x y : Owned} {ty : σ.Ty},
    σ.typed x ty = true → σ.typed y ty = true →
    (∀ front s back, path = front ++ s :: back → ∀ q t c d, walkPath σ idx x ty front = some (q, t) →
      walkPath σ idx y ty front = some (q, t) → x.at? q = some c → y.at? q = some d →
      σ.typed c t = true → σ.typed d t = true → PartAlike σ idx t c d s) →
    walkPath σ idx x ty path = walkPath σ idx y ty path
  | [], _, _, _, _, _, _ => by simp only [walkPath]
  | s :: path, x, y, ty, typedX, typedY, each => by
    have first : PartAlike σ idx ty x y s :=
      each [] s path rfl [] ty x y (by simp only [walkPath]) (by simp only [walkPath]) (by simp [Owned.at?])
        (by simp [Owned.at?]) typedX typedY
    rw [DescribeProof.ReferencesSelect.walk_cons, DescribeProof.ReferencesSelect.walk_cons]
    unfold PartAlike at first
    rw [first]
    cases part : (Writes.stepAt idx s).bind fun o => ObservationStep.part σ y ty o with
    | none => rfl
    | some e =>
      obtain ⟨p, el⟩ := e
      obtain ⟨o, step, partY⟩ := Option.bind_eq_some_iff.1 part
      obtain ⟨o', step', partX⟩ := Option.bind_eq_some_iff.1 (first.trans part)
      cases step.symm.trans step'
      obtain ⟨c, hereX⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el x o p typedX partX)
      obtain ⟨d, hereY⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el y o p typedY partY)
      have fitsX : σ.typed c el = true := ObligationProblem.part_typed laws typedX partX hereX
      have fitsY : σ.typed d el = true := ObligationProblem.part_typed laws typedY partY hereY
      simp only [Option.bind_some, hereX, hereY]
      rw [walk_alike laws (path := path) fitsX fitsY fun front s' back is_ q t c' d' walkX walkY atX atY typedC typedD => by
        refine each (s :: front) s' back (by rw [is_, List.cons_append]) (p ++ q) t c' d' ?_ ?_ ?_ ?_ typedC typedD
        · rw [DescribeProof.ReferencesSelect.walk_cons, first, part]
          simp only [Option.bind_some, hereX, walkX, Option.map_some]
        · rw [DescribeProof.ReferencesSelect.walk_cons, part]
          simp only [Option.bind_some, hereY, walkY, Option.map_some]
        · rw [rel_at?_append, hereX]
          exact atX
        · rw [rel_at?_append, hereY]
          exact atY]

/-- A direct nonempty formal path agrees before filtering for existence. -/
def Addressed (s : Store) (x y : Option Place) : Prop :=
  x = y ∧ ∀ p, y = some p → ∃ w, ownedAt s p = some w

@[simp] theorem Addressed.missing (s : Store) : Addressed s none none :=
  ⟨rfl, fun _ h => by cases h⟩

theorem Addressed.hit {s : Store} {p : Place} {w : Owned} (h : ownedAt s p = some w) :
    Addressed s (some p) (some p) :=
  ⟨rfl, fun q eq => by cases eq; exact ⟨_, h⟩⟩

theorem Addressed.filtered {s : Store} {x y : Option Place}
    (live : ∀ r, (s.root? r).isSome = true → s.rootExists r = true)
    (h : Addressed s x y) : x = y.filter s.placeExists := by
  obtain ⟨eq, holds⟩ := h
  rw [eq]
  cases y with
  | none => rfl
  | some p =>
    obtain ⟨w, hw⟩ := holds p rfl
    have here := (rel_placeExists_of_get live (ownedAt_get hw)).1
    simp [Option.filter, here]

/-- Below a reference to one place, agreement of the walks gives agreement of
the two places. A successful walk in the store has a value at its end, so
the test for existence keeps it. -/
theorem plain_path (laws : StateLaws σ) {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {root ver : String} {d : FormalReads} {p : Place} {ks : List Place} {base : σ.Ty}
    {V X : Owned} {path : SPath} (steps : path ≠ []) (formal : st.formal? root = some d)
    (plain : st.projectionOf root = none) (at_ : st.rootVer root = some ver)
    (typed : st.tyOf ver = some base) (placed : v.place root = some p)
    (capture : a.capture d = some (.ref p ks))
    (version : contentValue (evalAll σ v st) ver = some V) (actual : ownedAt a.store p = some X)
    (typedV : σ.typed V base = true) (typedX : σ.typed X base = true)
    (alike : walkPath σ (contentIndex (evalAll σ v st)) V base (path.canonical st.canon) =
      walkPath σ (contentIndex (evalAll σ v st)) X base (path.canonical st.canon)) :
    Addressed a.store (placeUnder σ st v root path)
      (formalPlace σ st v a root path) := by
  have some_ : path.canonical st.canon ≠ [] := by simpa [SPath.canonical] using steps
  have nonempty : (path.canonical st.canon).isEmpty = false := FormsProof.not_empty (a := []) some_
  unfold placeUnder placeAtPath formalPlace
  rw [placed, at_, formal]
  simp only [plain, nonempty, Bool.false_eq_true, ↓reduceIte, Growing.contentValue_some version,
    typed, ValueActs.intIn_eq, Option.bind_eq_bind, Option.bind_some, capture, selectedPlace, actual]
  rw [alike]
  cases walk : walkPath σ (contentIndex (evalAll σ v st)) X base (path.canonical st.canon) with
  | none => exact Addressed.missing _
  | some e =>
    obtain ⟨q, t⟩ := e
    have inside := walk_inside laws typedV some_ (alike.trans walk)
    obtain ⟨u, here, _⟩ := walk_present laws typedX walk
    have held : ownedAt a.store ⟨p.root, p.path ++ q⟩ = some u := by
      rw [ownedAt_suffix, actual, Option.bind_some, here]
    simp only [Option.bind_some, Option.pure_def, inside, ↓reduceIte]
    exact Addressed.hit held

/-! ## A subscript that selects by its offset -/

/-- In a type whose slot is the offset, an offset below the lengths of two values selects
one slot in both: the offset itself, or none where it is below zero. -/
theorem slot_offset (laws : StateLaws σ) {ty el : σ.Ty} {x y : Owned} {z n n' : Int} (element : σ.element ty = some el)
    (offset : slotIsOffset σ ty = true) (single : σ.selectsElement ty = true) (typedX : σ.typed x ty = true)
    (typedY : σ.typed y ty = true) (lenX : σ.measure ty "len" x = some n) (lenY : σ.measure ty "len" y = some n')
    (below : z < n) (below' : z < n') : σ.slot ty x z = σ.slot ty y z := by
  by_cases low : 0 ≤ z
  · obtain ⟨k, slotX⟩ := Option.isSome_iff_exists.1
      (laws.slot_inside ty el x z n typedX element single lenX low below)
    obtain ⟨k', slotY⟩ := Option.isSome_iff_exists.1
      (laws.slot_inside ty el y z n' typedY element single lenY low below')
    have one := (ObligationProblem.offset_slot laws offset slotX).trans
      (ObligationProblem.offset_slot laws offset slotY).symm
    rw [slotX, slotY, Int.ofNat.inj one]
  · rw [(laws.slot_outside ty el x z element fun _ _ inside => low inside.1).1,
      (laws.slot_outside ty el y z element fun _ _ inside => low inside.1).1]

/-! ## An enum of one variant -/

/-- Two values of an enum of one variant hold the same one. -/
theorem payload_one (laws : StateLaws σ) {ty : σ.Ty} {x y : Owned} {v : String}
    (variants : σ.variants ty = some [v]) (typedX : σ.typed x ty = true) (typedY : σ.typed y ty = true) :
    x.tag? = y.tag? := by
  obtain ⟨_, t, _, rfl, low⟩ := laws.variants x ty _ typedX variants
  obtain ⟨_, t', _, rfl, low'⟩ := laws.variants y ty _ typedY variants
  simp only [List.length_singleton, Nat.lt_one_iff] at low low'
  subst low low'
  rfl

/-! ## What an observation says of the parts -/

/-- The observation follows the path up to the part being compared.
It can stop early if it observes the whole enclosing value. -/
inductive Spans (idx : String → Option Int) (t : ObservationPath) : ObservationPath → SPath → Prop where
  | nil : Spans idx t [] []
  | whole (path : SPath) : t = [] → Spans idx t [] path
  | cons {s : ObservationStep} {p : SStep} {o : ObservationPath} {path : SPath} :
      SameStep idx s p → Spans idx t o path → Spans idx t (s :: o) (p :: path)

/-- Two contents observed alike along a path that goes on with `t` are observed alike by
`t` at the place the path leads to in both. A step the observation has no position for
is on no such path (`clean`). -/
theorem same_down {idx i : String → Option Int} {o t : ObservationPath} {path : SPath} (along : Spans idx t o path) :
    ∀ {base : Path} {ty ty' : σ.Ty} {x y c d : Owned} {q : Path},
      ((.missing ∉ o ∧ t.head? ≠ some .missing) ∨
        ∀ part ∈ observePath σ i (o ++ t) base ty (some x) false, part.typed = true) →
      observePath σ i (o ++ t) base ty (some x) false = observePath σ i (o ++ t) base ty (some y) false →
      walkPath σ idx x ty path = some (q, ty') → walkPath σ idx y ty path = some (q, ty') →
      x.at? q = some c → y.at? q = some d →
      observePath σ i t (base ++ q) ty' (some c) false = observePath σ i t (base ++ q) ty' (some d) false ∧
        t.head? ≠ some .missing := by
  induction along with
  | nil =>
    intro base ty ty' x y c d q clean same walkX _ atX atY
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walkX
    obtain ⟨rfl, rfl⟩ := walkX
    simp only [Owned.at?, Option.some.injEq] at atX atY
    subst atX atY
    rw [List.append_nil]
    refine ⟨same, ?_⟩
    rcases clean with clean | typed
    · exact clean.2
    cases t with
    | nil => exact nofun
    | cons s tail =>
      intro lost
      obtain rfl : s = .missing := Option.some.inj lost
      rw [List.nil_append, observe_missing] at typed
      exact nomatch typed _ List.mem_cons_self
  | whole path empty =>
    subst t
    intro base ty ty' x y c d q _ same _ _ atX atY
    rw [List.nil_append, observe_nil, observe_nil] at same
    have eq : x = y := Option.some.inj (congrArg ObservedPart.value (List.cons.inj same).1)
    subst y
    cases atX.symm.trans atY
    exact ⟨rfl, nofun⟩
  | @cons s p o path step below ih =>
    intro base ty ty' x y c d q clean same walkX walkY atX atY
    obtain ⟨ox, px, elx, stepX, partX, restX⟩ := walk_uncons walkX
    obtain ⟨oy, py, ely, stepY, partY, restY⟩ := walk_uncons walkY
    cases stepX.symm.trans stepY
    -- The value at the first step's part, on each side, and the walk on from it.
    have go : ∀ {w e : Owned} {pw : Path} {elw : σ.Ty},
        ((∃ c' r, w.at? pw = some c' ∧ walkPath σ idx c' elw path = some (r, ty') ∧ q = pw ++ r) ∨
          (path = [] ∧ q = pw ∧ ty' = elw)) → w.at? q = some e →
        ∃ c' r, w.at? pw = some c' ∧ walkPath σ idx c' elw path = some (r, ty') ∧ q = pw ++ r ∧ c'.at? r = some e := by
      intro w e pw elw rest at_
      rcases rest with ⟨c', r, here, walk, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [rel_at?_append, here] at at_
        exact ⟨c', r, here, walk, rfl, at_⟩
      · exact ⟨e, [], at_, by simp only [walkPath], by rw [List.append_nil], by simp [Owned.at?]⟩
    obtain ⟨x1, r, hereX, walkX1, eqX, atX1⟩ := go restX atX
    obtain ⟨y1, r', hereY, walkY1, eqY, atY1⟩ := go restY atY
    rw [List.cons_append] at clean same
    -- From the first step on, both sides being at one part.
    have rest : ∀ (tail : px = py ∧ elx = ely),
        ((.missing ∉ o ∧ t.head? ≠ some .missing) ∨
          ∀ part ∈ observePath σ i (o ++ t) (base ++ px) elx (some x1) false, part.typed = true) →
        observePath σ i (o ++ t) (base ++ px) elx (some x1) false =
          observePath σ i (o ++ t) (base ++ px) elx (some y1) false →
        observePath σ i t (base ++ q) ty' (some c) false = observePath σ i t (base ++ q) ty' (some d) false ∧
          t.head? ≠ some .missing := by
      rintro ⟨rfl, rfl⟩ clean' same'
      have eq : r = r' := List.append_cancel_left (eqX.symm.trans eqY)
      subst eq
      have done := ih clean' same' walkX1 walkY1 atX1 atY1
      rw [List.append_assoc, ← eqX] at done
      exact done
    cases s <;> cases p <;> simp only [SameStep] at step
    · next f _ =>
      subst step
      obtain rfl : ox = .field f := (Option.some.inj stepX).symm
      obtain ⟨⟨k, el⟩, field, eq⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from partX)
      cases eq
      obtain ⟨⟨k', el'⟩, field', eq⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from partY)
      cases eq
      cases field.symm.trans field'
      rw [observe_field i f _ base ty el k _ field] at clean same
      rw [observe_field i f _ base ty el k _ field] at same
      simp only [Option.isSome_some, ite_true, Option.bind_some, hereX, hereY] at clean same
      exact rest ⟨rfl, rfl⟩
        (clean.imp (fun out => ⟨fun inside => out.1 (List.mem_cons_of_mem _ inside), out.2⟩) id) same
    · next vn f _ _ =>
      obtain ⟨rfl, rfl⟩ := step
      obtain rfl : ox = .payload vn f := (Option.some.inj stepX).symm
      simp only [ObservationStep.part] at partX partY
      cases variants : σ.variants ty with
      | none => rw [variants] at partX; cases partX
      | some vs =>
        cases field : σ.payloadField ty vn f with
        | none => rw [variants, field] at partX; cases partX
        | some e =>
          obtain ⟨k, el⟩ := e
          rw [variants, field] at partX partY
          dsimp only at partX partY
          split at partX
          · next chosen =>
            cases partX
            split at partY
            · next chosen' =>
              cases partY
              rw [observe_payload i vn f _ base ty _ k vs _ variants field] at clean same
              rw [observe_payload i vn f _ base ty _ k vs _ variants field] at same
              simp only [Option.bind_some, chosen, chosen', ite_true, hereX, hereY] at clean same
              exact rest ⟨rfl, rfl⟩
                (clean.imp (fun out => ⟨fun inside => out.1 (List.mem_cons_of_mem _ inside), out.2⟩)
                  fun typed one inside => typed one (List.mem_cons_of_mem _ inside)) (List.cons.inj same).2
            · cases partY
          · cases partX
    · next z i' =>
      obtain rfl : ox = .index z := by
        have eq : (idx i').map ObservationStep.index = some ox := stepX
        rw [step] at eq
        exact (Option.some.inj eq).symm
      simp only [ObservationStep.part] at partX partY
      cases element : σ.element ty with
      | none => rw [element] at partX; cases partX
      | some el =>
        rw [element] at partX partY
        cases slotX : σ.slot ty x z with
        | none => rw [slotX] at partX; cases partX
        | some k =>
          cases slotY : σ.slot ty y z with
          | none => rw [slotY] at partY; cases partY
          | some k' =>
            rw [slotX] at partX
            rw [slotY] at partY
            cases partX
            cases partY
            rw [observe_index i z _ base ty _ _ element, slotX] at clean same
            rw [observe_index i z _ base ty _ _ element, slotY] at same
            dsimp only at clean same
            obtain ⟨mark, tail⟩ := words_split _ _ (slotWords_descriptor base ty x z) (slotWords_descriptor base ty y z)
              rfl rfl same
            have one : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number mark))
            subst one
            rw [hereX] at clean tail
            rw [hereY] at tail
            exact rest ⟨rfl, rfl⟩
              (clean.imp (fun out => ⟨fun inside => out.1 (List.mem_cons_of_mem _ inside), out.2⟩)
                fun typed one inside => typed one (List.mem_append_right _ (List.mem_cons_of_mem _ inside))) tail
    · rcases clean with clean | clean
      · exact absurd List.mem_cons_self clean.1
      · rw [observe_missing] at clean
        exact nomatch clean _ List.mem_cons_self

/-- Two values whose observations of a payload step are one hold one variant. -/
theorem payload_named {i : String → Option Int} {vn f : String} {t : ObservationPath} {base : Path} {ty el : σ.Ty}
    {k : Nat} {vs : List String} {x y : Owned} (variants : σ.variants ty = some vs)
    (field : σ.payloadField ty vn f = some (k, el))
    (same : observePath σ i (.payload vn f :: t) base ty (some x) false =
      observePath σ i (.payload vn f :: t) base ty (some y) false) : x.tag? = y.tag? := by
  rw [observe_payload i vn f _ base ty el k vs _ variants field,
    observe_payload i vn f _ base ty el k vs _ variants field] at same
  have number := congrArg ObservedPart.number (List.cons.inj same).1
  simp only [Option.bind_some] at number
  cases tagX : x.tag? with
  | none =>
    cases tagY : y.tag? with
    | none => rfl
    | some _ => rw [tagX, tagY] at number; cases number
  | some n =>
    cases tagY : y.tag? with
    | none => rw [tagX, tagY] at number; cases number
    | some n' =>
      rw [tagX, tagY] at number
      simp only [Option.map_some, Option.some.injEq] at number
      rw [Int.ofNat.inj number]

/-- Two values whose observations of an offset are one have one slot there. -/
theorem subscript_named {i : String → Option Int} {z : Int} {t : ObservationPath} {base : Path} {ty el : σ.Ty}
    {x y : Owned} (element : σ.element ty = some el)
    (same : observePath σ i (.index z :: t) base ty (some x) false =
      observePath σ i (.index z :: t) base ty (some y) false) : σ.slot ty x z = σ.slot ty y z := by
  rw [observe_index i z _ base ty el _ element, observe_index i z _ base ty el _ element] at same
  cases slotX : σ.slot ty x z with
  | none =>
    cases slotY : σ.slot ty y z with
    | none => rfl
    | some _ =>
      rw [slotX, slotY] at same
      have both := words_split _ _ (slotWords_descriptor base ty x z) (slotWords_descriptor base ty y z) rfl rfl same
      exact nomatch congrArg ObservedPart.number both.1
  | some k =>
    cases slotY : σ.slot ty y z with
    | none =>
      rw [slotX, slotY] at same
      have both := words_split _ _ (slotWords_descriptor base ty x z) (slotWords_descriptor base ty y z) rfl rfl same
      exact nomatch congrArg ObservedPart.number both.1
    | some k' =>
      rw [slotX, slotY] at same
      have both := words_split _ _ (slotWords_descriptor base ty x z) (slotWords_descriptor base ty y z) rfl rfl same
      exact congrArg (Option.map Int.toNat) (congrArg ObservedPart.number both.1)

/-- Two values observed whole and alike are one. -/
theorem within_named {i : String → Option Int} {base : Path} {ty : σ.Ty} {x y : Owned}
    (same : observePath σ i [] base ty (some x) false = observePath σ i [] base ty (some y) false) : x = y := by
  rw [observe_nil, observe_nil] at same
  exact Option.some.inj (congrArg ObservedPart.value (List.cons.inj same).1)

/-- An observation along a path is one for any other reading of the positions that gives
the path's subscripts the same integers. -/
theorem along_reindex {idx idx' : String → Option Int} {o : ObservationPath} {path : SPath} (along : Along idx o path)
    (same : ∀ y ∈ path.subscripts, idx y = idx' y) : Along idx' o path := by
  induction along with
  | nil => exact .nil
  | @cons s p o path step below ih =>
    refine .cons ?_ (ih fun y inside => same y ?_)
    · cases s <;> cases p <;> simp only [SameStep] at step ⊢
      · exact step
      · exact step
      · next z x => exact (same x (by simp [SPath.subscripts])).symm.trans step
    · unfold SPath.subscripts at inside ⊢
      rw [List.mem_filterMap] at inside ⊢
      obtain ⟨one, listed, is_⟩ := inside
      exact ⟨one, List.mem_cons_of_mem _ listed, is_⟩

end LedAlike

end Kernel
