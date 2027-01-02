module

public import Whitefoot.DescribeProof.HeldReferences.Access

/-!
# What it is for a target to resolve to what a reference holds, part by part

`targetAt` in the parts a proof that forms a reference gives one by one (`targetAt_open`),
for a target that names no length of selected entries (`Fixed.noLength`).
A path is extended by another where what the one selects is what the other starts from
(`selected_append`). Of the places a held reference refers to, the one that is above a
place that a path from it leads to is above every place on the way (`source_above`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Writes ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-! ## The parts of `targetAt` -/

/-- The place a target's path names in a store, from what its root's paths start from. -/
def pathPlace (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (tg : RefTarget) (p : Place) (baseTy : σ.Ty)
    (parent : Held) : Option Place :=
  if tg.path.isEmpty then some p else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path

/-- A place lies in what a root's paths start from. -/
def Inside (st : State σ) (tg : RefTarget) (p : Place) (parent : Held) (q : Place) : Prop :=
  ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome = true

/-- What `targetAt` asks of the run of the elements `es` of the array `b`. -/
structure RunThere (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (tg : RefTarget) (p : Place)
    (baseTy : σ.Ty) (parent : Held) (b : Place) (es : List Place) (ty : σ.Ty) : Prop where
  nodup : es.Nodup
  element : (σ.element ty).isSome = true
  leads : ∃ q, pathPlace σ st v s tg p baseTy parent = some q ∧ tg.capture.leadsTo q b = true
  array : (tg.path = [] ∧ (st.projectionOf tg.root).isSome = true) ∨ (ownedAt s b).isSome = true
  each : ∀ q ∈ es, b.covers q = true ∧ Inside st tg p parent q

theorem runThere_iff {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {p : Place} {baseTy : σ.Ty}
    {parent : Held} {b : Place} {es : List Place} {ty : σ.Ty} :
    (decide es.Nodup && (σ.element ty).isSome &&
      (if tg.path.isEmpty then some p
        else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
      ((tg.path.isEmpty && (st.projectionOf tg.root).isSome) || (ownedAt s b).isSome) &&
      es.all fun q => b.covers q &&
        ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true ↔
      RunThere σ st v s tg p baseTy parent b es ty := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, (Option.any_eq_true _ _).1 h3, h4.imp (fun z => ⟨List.isEmpty_iff.1 z.1, z.2⟩) id, h5⟩
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true]
    exact ⟨⟨⟨⟨h.nodup, h.element⟩, (Option.any_eq_true _ _).2 h.leads⟩,
      h.array.imp (fun z => ⟨List.isEmpty_iff.2 z.1, z.2⟩) id⟩, h.each⟩

/-- What `targetAt` asks of what a reference to the type `ty` holds, where the target's root
has the place `p`, its version the type `baseTy`, and its paths start from `parent`. -/
def WayTo (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (tg : RefTarget) (p : Place) (baseTy : σ.Ty)
    (parent : Held) (ty : σ.Ty) : Held → Prop
  | .owned _ => False
  | .range b es _ => tg.capture.isRun = true ∧ RunThere σ st v s tg p baseTy parent b.toPlace es ty
  | .ref q _ =>
    (tg.capture = .plain ∧ (pathTy σ baseTy tg.path).any (σ.sameTy ty) = true ∧
      selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path = some q) ∨
    (tg.capture.isSaved = true ∧ tg.capture.isRun = false ∧
      (∃ q1, pathPlace σ st v s tg p baseTy parent = some q1 ∧ q1.covers q = true) ∧ Inside st tg p parent q) ∨
    ∃ par way sourceTy g, tg.capture = .element par way ∧ (st.tyOf par).bind σ.referent = some sourceTy ∧
      contentIn (evalAll σ v st) par = some g ∧ (pathTy σ sourceTy way).any (σ.sameTy ty) = true ∧
      selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy g way = some q ∧
      ((∃ b es ks, g = .range b es ks ∧ RunThere σ st v s tg p baseTy parent b.toPlace es sourceTy ∧ b.toPlace ≠ q) ∨
        ∃ q' ks, g = .ref q' ks ∧ (∃ q1, pathPlace σ st v s tg p baseTy parent = some q1 ∧ q1.covers q' = true) ∧
          Inside st tg p parent q')

theorem targetAt_iff {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {h : Held} {ty : σ.Ty} {p : Place}
    {ver : String} {baseTy : σ.Ty} {parent : Held} (hp : v.place tg.root = some p) (hr : st.rootVer tg.root = some ver)
    (hv : st.isVer ver = true) (hty : st.tyOf ver = some baseTy)
    (hb : parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent) (noLength : tg.entriesLength = false) :
    targetAt σ st v s tg h ty = true ↔ WayTo σ st v s tg p baseTy parent ty h := by
  cases h with
  | owned _ =>
    constructor
    · intro z
      rw [target_refers] at z
      cases z
    · exact False.elim
  | range b es ks =>
    show _ ↔ _ ∧ _
    rw [← runThere_iff, ← Bool.and_eq_true]
    unfold targetAt
    dsimp only [Id.run, pure, bind]
    simp [hp, hr, hv, hty, hb]
  | ref q ks =>
    show _ ↔ _ ∨ _ ∨ _
    by_cases plain : tg.capture = .plain
    · have one : targetAt σ st v s tg (.ref q ks) ty = true ↔ ((pathTy σ baseTy tg.path).any (σ.sameTy ty) &&
          selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path == some q) = true := by
        unfold targetAt
        dsimp only [Id.run, pure, bind]
        simp [hp, hr, hv, hty, hb, plain]
      rw [one, Bool.and_eq_true, beq_iff_eq]
      constructor
      · exact fun z => .inl ⟨plain, z⟩
      · rintro (⟨_, z⟩ | ⟨z, _⟩ | ⟨_, _, _, _, z, _⟩)
        · exact z
        · rw [plain] at z
          cases z
        · rw [plain] at z
          cases z
    cases hsv : tg.capture.isSaved with
    | true =>
      have one : targetAt σ st v s tg (.ref q ks) ty = true ↔ (!tg.capture.isRun &&
          (if tg.path.isEmpty then some p
            else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true := by
        unfold targetAt
        dsimp only [Id.run, pure, bind]
        simp [hp, hr, hv, hty, hb, plain, hsv, noLength]
      rw [one, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true]
      constructor
      · exact fun z => .inr (.inl ⟨rfl, z.1.1, z.1.2, z.2⟩)
      · rintro (⟨z, _⟩ | ⟨_, z1, z2, z3⟩ | ⟨_, _, _, _, z, _⟩)
        · exact absurd z plain
        · exact ⟨⟨z1, z2⟩, z3⟩
        · rw [z] at hsv
          cases hsv
    | false =>
      cases hc : tg.capture with
      | plain => exact absurd hc plain
      | saved _ => rw [hc] at hsv; cases hsv
      | element par way =>
        have other : ∀ {P Q : Prop}, (Capture.element par way = .plain ∧ P) ∨ ((false : Bool) = true ∧ Q) ∨
            (∃ par' way' sourceTy g, Capture.element par way = .element par' way' ∧
              (st.tyOf par').bind σ.referent = some sourceTy ∧ contentIn (evalAll σ v st) par' = some g ∧
              (pathTy σ sourceTy way').any (σ.sameTy ty) = true ∧
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy g way' = some q ∧
              ((∃ b es ks, g = .range b es ks ∧ RunThere σ st v s tg p baseTy parent b.toPlace es sourceTy ∧
                b.toPlace ≠ q) ∨
              ∃ q' ks, g = .ref q' ks ∧ (∃ q1, pathPlace σ st v s tg p baseTy parent = some q1 ∧
                q1.covers q' = true) ∧ Inside st tg p parent q')) →
            ∃ sourceTy g, (st.tyOf par).bind σ.referent = some sourceTy ∧ contentIn (evalAll σ v st) par = some g ∧
              (pathTy σ sourceTy way).any (σ.sameTy ty) = true ∧
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy g way = some q ∧
              ((∃ b es ks, g = .range b es ks ∧ RunThere σ st v s tg p baseTy parent b.toPlace es sourceTy ∧
                b.toPlace ≠ q) ∨
              ∃ q' ks, g = .ref q' ks ∧ (∃ q1, pathPlace σ st v s tg p baseTy parent = some q1 ∧
                q1.covers q' = true) ∧ Inside st tg p parent q') := by
          rintro P Q (⟨z, _⟩ | ⟨z, _⟩ | ⟨par', way', sourceTy, g, z, rest⟩)
          · cases z
          · cases z
          · cases z
            exact ⟨sourceTy, g, rest⟩
        cases hrt : (st.tyOf par).bind σ.referent with
        | none =>
          constructor
          · intro z
            unfold targetAt at z
            simp [hp, hr, hv, hty, hb, hc, hrt, Capture.isSaved] at z
          · intro z
            obtain ⟨_, _, z, _⟩ := other z
            rw [hrt] at z
            cases z
        | some sourceTy =>
        cases hg : contentIn (evalAll σ v st) par with
        | none =>
          constructor
          · intro z
            unfold targetAt at z
            simp [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] at z
          · intro z
            obtain ⟨_, _, _, z, _⟩ := other z
            rw [hg] at z
            cases z
        | some g =>
        cases g with
        | owned _ =>
          constructor
          · intro z
            unfold targetAt at z
            simp [hp, hr, hv, hty, hb, hc, hg, hrt, noLength, Capture.isSaved] at z
          · intro z
            obtain ⟨_, _, _, z, _, _, ⟨_, _, _, z', _⟩ | ⟨_, _, z', _⟩⟩ := other z
            · rw [hg, z'] at z
              cases z
            · rw [hg, z'] at z
              cases z
        | ref q' ks' =>
          have one : targetAt σ st v s tg (.ref q ks) ty = true ↔ ((pathTy σ sourceTy way).any (σ.sameTy ty) &&
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy (.ref q' ks') way == some q &&
              ((if tg.path.isEmpty then some p
                else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q') &&
                ((st.rangeSource tg.root "").versionPath (some p) (some parent) q').isSome)) = true := by
            unfold targetAt
            dsimp only [Id.run, pure, bind]
            simp [hp, hr, hv, hty, hb, hc, hg, hrt, noLength, Capture.isSaved]
          rw [one, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨⟨z1, z2⟩, z3, z4⟩
            exact .inr (.inr ⟨par, way, sourceTy, _, rfl, hrt, hg, z1, z2,
              .inr ⟨q', ks', rfl, (Option.any_eq_true _ _).1 z3, z4⟩⟩)
          · intro z
            obtain ⟨ty', g', z1, z2, z3, z4, z5⟩ := other z
            rw [hrt] at z1
            cases z1
            rw [hg] at z2
            cases z2
            rcases z5 with ⟨_, _, _, z5, _⟩ | ⟨_, _, z5, z6, z7⟩
            · cases z5
            · cases z5
              exact ⟨⟨z3, z4⟩, (Option.any_eq_true _ _).2 z6, z7⟩
        | range b es ks' =>
          have one : targetAt σ st v s tg (.ref q ks) ty = true ↔ ((pathTy σ sourceTy way).any (σ.sameTy ty) &&
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy (.range b es ks') way == some q &&
              ((decide es.Nodup && (σ.element sourceTy).isSome &&
                (if tg.path.isEmpty then some p
                  else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any
                    (tg.capture.leadsTo · b) &&
                ((tg.path.isEmpty && (st.projectionOf tg.root).isSome) || (ownedAt s b).isSome) &&
                es.all fun q => b.covers q &&
                  ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) &&
                b.toPlace != q)) = true := by
            unfold targetAt
            dsimp only [Id.run, pure, bind]
            simp [hp, hr, hv, hty, hb, hc, hg, hrt, noLength, Capture.isSaved]
          rw [one, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true (_ && _) (b.toPlace != q), beq_iff_eq,
            runThere_iff, bne_iff_ne]
          constructor
          · rintro ⟨⟨z1, z2⟩, z3, z4⟩
            exact .inr (.inr ⟨par, way, sourceTy, _, rfl, hrt, hg, z1, z2, .inl ⟨b, es, ks', rfl, z3, z4⟩⟩)
          · intro z
            obtain ⟨ty', g', z1, z2, z3, z4, z5⟩ := other z
            rw [hrt] at z1
            cases z1
            rw [hg] at z2
            cases z2
            rcases z5 with ⟨_, _, _, z5, z6, z7⟩ | ⟨_, _, z5, _⟩
            · cases z5
              exact ⟨⟨z3, z4⟩, z6, z7⟩
            · cases z5
      | _ =>
        constructor
        · intro z
          unfold targetAt at z
          simp [hp, hr, hv, hty, hb, hc, Capture.isSaved] at z
        · rintro (⟨z, _⟩ | ⟨z, _⟩ | ⟨_, _, _, _, z, _⟩) <;> cases z

/-- The parts of `targetAt`, with what the target's root has. -/
theorem targetAt_open {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (at_ : targetAt σ st v s tg h ty = true) (noLength : tg.entriesLength = false) :
    ∃ p ver baseTy parent, v.place tg.root = some p ∧ st.rootVer tg.root = some ver ∧ st.isVer ver = true ∧
      st.tyOf ver = some baseTy ∧ parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent ∧
      WayTo σ st v s tg p baseTy parent ty h := by
  obtain ⟨p, ver, baseTy, place, root, isVer, typed, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have some_ : ∃ parent, parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent := by
    cases h with
    | owned _ => exact source.elim
    | range b es ks => exact source.2.2.2.imp fun _ one => one.1
    | ref q ks =>
      rcases source with ⟨_, _, parent, one, _⟩ | ⟨_, _, _, parent, one, _⟩ | ⟨num, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, rest⟩
      · exact ⟨parent, one⟩
      · exact ⟨parent, one⟩
      · rw [noLength] at num
        cases num
      · rcases rest with ⟨_, _, _, _, run, _⟩ | ⟨_, _, _, parent, one, _⟩
        · exact run.2.2.imp fun _ one => one.1
        · exact ⟨parent, one⟩
  obtain ⟨parent, hb⟩ := some_
  exact ⟨p, ver, baseTy, parent, place, root, isVer, typed, hb, (targetAt_iff place root isVer typed hb noLength).1 at_⟩

/-- What a target that leads to a run says of the run. No run is a length. -/
theorem targetAt_run {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget} {b : RunBase} {es ks : List Place}
    {ty : σ.Ty} (at_ : targetAt σ st v s tg (.range b es ks) ty = true) : tg.capture.isRun = true ∧
      ∃ p baseTy parent, RunThere σ st v s tg p baseTy parent b.toPlace es ty := by
  have at_ : targetAt σ st v s { tg with entriesLength := false } (.range b es ks) ty = true := at_
  obtain ⟨p, _, baseTy, parent, _, _, _, _, _, isRun, run⟩ := targetAt_open at_ rfl
  exact ⟨isRun, p, baseTy, parent, run.nodup, run.element, run.leads, run.array, run.each⟩

/-! ## Paths one after another -/

theorem walk_append {idx : String → Option Int} : ∀ (p r : SPath) (w c : Owned) (ty t t' : σ.Ty) (q q' : Path),
    walkPath σ idx w ty p = some (q, t) → w.at? q = some c → walkPath σ idx c t r = some (q', t') →
    walkPath σ idx w ty (p ++ r) = some (q ++ q', t')
  | [], r, w, c, ty, t, t', q, q', one, here, two => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at one
    obtain ⟨rfl, rfl⟩ := one
    rw [at_nil, Option.some.injEq] at here
    subst here
    exact two
  | s :: p, r, w, c, ty, t, t', q, q', one, here, two => by
    obtain ⟨o, tp, el, step, part, rest⟩ := walk_uncons one
    rcases rest with ⟨c', r', here', walk, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [rel_at?_append, here', Option.bind_some] at here
      have rec_ := walk_append p r c' c el t t' r' q' walk here two
      rw [List.cons_append, walk_cons, step, Option.bind_some, part, Option.bind_some]
      simp only [here', rec_, Option.map_some, List.append_assoc]
    · rw [List.cons_append, walk_cons, step, Option.bind_some, part, Option.bind_some]
      simp only [here, List.nil_append, two, Option.map_some]

/-- What a path selects from one place, and how. -/
theorem selected_one {s : Store} {idx : String → Option Int} {ty : σ.Ty} {y q : Place} {ks : List Place} {path : SPath} :
    selectedPlace σ s idx ty (.ref y ks) path = some q ↔ (path = [] ∧ y = q) ∨
      (path ≠ [] ∧ ∃ w r t, ownedAt s y = some w ∧ walkPath σ idx w ty path = some (r, t) ∧
        (⟨y.root, y.path ++ r⟩ : Place) = q) := by
  unfold selectedPlace
  dsimp only
  cases path with
  | nil => simp
  | cons step rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, false_or, ne_eq,
      not_false_eq_true, true_and]
    constructor
    · intro sel
      obtain ⟨w, held, sel⟩ := Option.bind_eq_some_iff.1 sel
      obtain ⟨⟨r, t⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 sel
      exact ⟨w, r, t, held, walk, Option.some.inj eq⟩
    · rintro ⟨w, r, t, held, walk, eq⟩
      exact Option.bind_eq_some_iff.2 ⟨w, held, Option.bind_eq_some_iff.2 ⟨(r, t), walk, congrArg some eq⟩⟩

/-- A path extends another where what the one selects is what the other starts from. -/
theorem selected_append (laws : StateLaws σ) {s : Store} {idx : String → Option Int} {ty mid : σ.Ty} {g : Held}
    {path more : SPath} {q0 q : Place} {ks : List Place} (sel : selectedPlace σ s idx ty g path = some q0)
    (typed : pathTy σ ty path = some mid) (next : selectedPlace σ s idx mid (.ref q0 ks) more = some q) :
    selectedPlace σ s idx ty g (path ++ more) = some q := by
  have one : ∀ (y : Place) (ks' : List Place) (ty : σ.Ty) (path : SPath),
      selectedPlace σ s idx ty (.ref y ks') path = some q0 → pathTy σ ty path = some mid →
      selectedPlace σ s idx ty (.ref y ks') (path ++ more) = some q := by
    intro y ks' ty path sel typed
    rcases selected_one.1 next with ⟨rfl, rfl⟩ | ⟨ne', c, r', t', held', walk', eq'⟩
    · rw [List.append_nil]
      exact sel
    · rcases selected_one.1 sel with ⟨rfl, rfl⟩ | ⟨ne, _⟩
      · rw [show mid = ty from (Option.some.inj typed).symm] at walk'
        exact selected_one.2 (.inr ⟨ne', c, r', t', held', walk', eq'⟩)
      · obtain ⟨w, r, t, held, rfl, walk, here⟩ := selected_ref sel held'
        have same : t = mid := Option.some.inj ((afterPath_walk laws path w ty r t walk).1.symm.trans typed)
        subst same
        refine selected_one.2 (.inr ⟨fun e => ne (List.append_eq_nil_iff.1 e).1, w, r ++ r', t', held,
          walk_append path more w c ty t t' r r' walk here walk', Eq.trans ?_ eq'⟩)
        show (⟨y.root, y.path ++ (r ++ r')⟩ : Place) = ⟨y.root, (y.path ++ r) ++ r'⟩
        rw [List.append_assoc]
  cases g with
  | owned w => simp [selectedPlace] at sel
  | ref y ks' => exact one y ks' ty path sel typed
  | range b es ks' =>
    obtain ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    have typed' : pathTy σ el rest = some mid := by
      rw [pathTy, hel] at typed
      exact typed
    exact selected_run.2 ⟨i, rest ++ more, z, el, e, rfl, hz, h0, hel, hq, one e [] el rest sel typed'⟩

/-- Of the places a reference refers to, one above a place that lies below what a path
selects is above that too, where the elements of a run lie apart. -/
theorem source_above {s : Store} {idx : String → Option Int} {g : Held} {ty : σ.Ty} {path : SPath} {q x : Place}
    (sel : selectedPlace σ s idx ty g path = some q) (below : q.covers x = true)
    (apart : ∀ b es ks, g = .range b es ks → placesApart es = true) {y : Place × σ.Ty} (mem : y ∈ g.typedPlaces ty)
    (above : y.1.covers x = true) : y.1.covers q = true := by
  cases g with
  | owned _ => cases mem
  | ref p ks =>
    rw [List.mem_singleton.1 mem]
    exact selected_covers sel
  | range b es ks =>
    obtain ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    obtain ⟨el', _, one⟩ := List.mem_flatMap.1 mem
    obtain ⟨e', among, eq⟩ := List.mem_map.1 one
    subst eq
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 among
    have over := selected_covers sel
    have same := placesApart_index (apart b es ks rfl) hq hj (covers_through over below) above
    rw [same, hj] at hq
    cases hq
    exact over

/-! ## Steps below a place of a set -/

theorem reached_again {s : Store} {A : Place → σ.Ty → Prop} {y : Place} {ty : σ.Ty}
    (h : Reached σ s (Reached σ s A) y ty) : Reached σ s A y ty := by
  obtain ⟨u, tu, ⟨u', tu', one, way⟩, way'⟩ := h
  exact ⟨u', tu', one, ledFrom_trans way way'⟩

theorem reached_mem {s : Store} {A : Place → σ.Ty → Prop} {y : Place} {ty : σ.Ty} (h : A y ty) : Reached σ s A y ty :=
  ⟨y, ty, h, ledFrom_self s _ _⟩

theorem covers_below (p : Place) (r : Path) : p.covers (Place.below p r) = true :=
  covers_iff.2 ⟨rfl, List.prefix_append p.path r⟩

/-- Two places one step above the same place are the same. -/
theorem below_last {p u : Place} {r : Path} {k n : Nat} (eq : Place.below p (r.concat k) = Place.below u [n]) :
    Place.below p r = u := by
  obtain ⟨root, path⟩ := p
  obtain ⟨root', path'⟩ := u
  have roots : root = root' := congrArg Place.root eq
  have paths : path ++ r.concat k = path' ++ [n] := congrArg Place.path eq
  rw [List.concat_eq_append, ← List.append_assoc] at paths
  have above : path ++ r = path' := (List.append_inj' paths rfl).1
  show (⟨root, path ++ r⟩ : Place) = ⟨root', path'⟩
  rw [roots, above]

/-- A place steps lead to from one the reference resolves through is one too, and is beside
the set only where that is. -/
theorem placed_led {s : Store} {A : Place → σ.Ty → Prop} {y : Place × σ.Ty} {q : Place} {el : σ.Ty}
    (at_ : Placed σ s A y) (way : LedFrom σ s y.1 y.2 q el) :
    Placed σ s (Reached σ s A) (q, el) ∧ (Wordlike σ s (Reached σ s A) q → Wordlike σ s A y.1) := by
  rcases at_ with one | word
  · have there : Reached σ s A q el := ⟨y.1, y.2, one, way⟩
    refine ⟨.inl there, fun no => ?_⟩
    have := no q el (reached_mem there)
    rw [covers_self] at this
    cases this
  · obtain ⟨p, rfl, way⟩ := way
    have below : ∀ r : Path, r <+: p → Wordlike σ s (Reached σ s A) (y.1.below r) := fun r _ x tx there =>
      wordlike_below word.beside (covers_below y.1 r) x tx (reached_again there)
    have type : (y.1.below p).root.isConstant = true ∨ WordType σ el := by
      rcases word.type with constant | type
      · exact .inl constant
      · rcases leads_first way with ⟨_, same⟩ | ⟨_, _, _, _, step, _⟩
        · rw [← same]
          exact .inr type
        · exact absurd step (type.whole _ _ _)
    refine ⟨.inr ⟨below p (List.prefix_refl p), fun u n eq le => ?_, type⟩, fun _ => word.beside⟩
    rcases List.eq_nil_or_concat p with rfl | ⟨r, k, rfl⟩
    · have same : y.1.below [] = y.1 := by simp [Place.below]
      exact fun x tx there => word.table u n (same.symm.trans eq) le x tx (reached_again there)
    · have same : y.1.below r = u := below_last eq
      rw [← same]
      exact below r ⟨[k], by simp⟩

theorem placed_same {s : Store} {A : Place → σ.Ty → Prop} {y : Place × σ.Ty} (at_ : Placed σ s A y) :
    Placed σ s (Reached σ s A) y := (placed_led at_ (ledFrom_self s y.1 y.2)).1

/-- Steps of a type with elements start with a slot. -/
theorem led_slot (laws : StateLaws σ) {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path}
    (way : TypeLeads σ tags ty q el) (ne : q ≠ []) :
    σ.element ty = none ∨ (slotUnder σ ty q).isSome = true := by
  cases h : σ.element ty with
  | none => exact .inl rfl
  | some e =>
    refine .inr ?_
    rcases leads_first way with ⟨eq, _⟩ | ⟨t, u, mid, rfl, step, _⟩
    · exact absurd eq ne
    · obtain ⟨k, rfl, _⟩ := typeStep_slot laws step (by rw [h]; rfl)
      have eq : σ.toRelSetting.slotPath ty k ++ u = σ.slotsPath ty ++ k :: u := by simp [RelSetting.slotPath]
      simp only [eq, slotUnder_of, Option.isSome_some]

/-- What lies below a slot lies in that slot. -/
theorem slot_below {ty : σ.Ty} {q : Path} (h : (slotUnder σ ty q).isSome = true) (r : Path) :
    (slotUnder σ ty (q ++ r)).isSome = true := by
  unfold slotUnder at h ⊢
  split at h
  · next pre =>
    obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 pre
    rw [List.append_assoc, ite_eq_left (List.isPrefixOf_iff_prefix.2 ⟨u ++ r, rfl⟩)]
    cases u with
    | nil => simp at h
    | cons k u => simp only [List.cons_append, slotUnder_slot, Option.isSome_some]
  · cases h

end HeldReferences
end DescribeProof
end Kernel
