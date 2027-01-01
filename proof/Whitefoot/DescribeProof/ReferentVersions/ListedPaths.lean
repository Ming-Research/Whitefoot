module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayPaths
public import Whitefoot.DescribeProof.ReferentVersions.ReturnFields
public import Whitefoot.DescribeProof.ReferentVersions.HeaderDeclarations

/-! # The declared path of a listed header write (#2263)

A listed place that an entry of the declaration takes in lies below the
entry's static steps, or is the word of the same measure. The row entry
selected for the declared region then ends at a path of fields and payloads
above the place, or at that measure.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof

/-- The observation of a declared step where no position has a value. -/
def emptyStep : SStep → ObservationStep
  | .field f => .field f
  | .payload v f => .payload v f
  | .index _ => .missing

theorem region_emptyStep (r : RowRegion) : r.region (fun _ => none) =
    r.path.map emptyStep ++ (match r.selection with
      | .whole => []
      | .measure m => [.measure m]
      | sel => [.group sel]) ++ r.suffix.map emptyStep := by
  have path : ∀ p : SPath, (p.map fun s => match s with
        | .field f => ObservationStep.field f
        | .payload v f => .payload v f
        | .index _ => .missing) = p.map emptyStep := by
    intro p
    apply List.map_congr_left
    intro s _
    cases s <;> rfl
  unfold RowRegion.region
  rw [← path r.path, ← path r.suffix]
  cases r.selection <;> rfl

private theorem place_prefix : ∀ (P T : SPath) (rest : ObservationPath), (∀ x, SStep.index x ∉ P) →
    (∀ s o, rest ≠ placeStep s :: o) → P.map placeStep <+: T.map emptyStep ++ rest → P <+: T
  | [], _, _, _, _, _ => List.nil_prefix
  | s :: P, [], rest, _, stop, pre => by
    obtain ⟨o, eq⟩ := pre
    exact (stop s (P.map placeStep ++ o) eq.symm).elim
  | s :: P, t :: T, rest, static, stop, pre => by
    obtain ⟨head, tail⟩ := List.cons_prefix_cons.mp pre
    have same : s = t := by
      cases s with
      | index x => exact absurd List.mem_cons_self (static x)
      | field f => cases t <;> cases head <;> rfl
      | payload v f => cases t <;> cases head <;> rfl
    exact List.cons_prefix_cons.mpr
      ⟨same, place_prefix P T rest (fun x h => static x (List.mem_cons_of_mem _ h)) stop tail⟩

private theorem grouped {sel : SRowSelection} {P path suffix : SPath} (static : ∀ x, SStep.index x ∉ P)
    (pre : P.map placeStep <+: path.map emptyStep ++ [.group sel] ++ suffix.map emptyStep) : P <+: path := by
  rw [List.append_assoc] at pre
  refine place_prefix P path _ static ?_ pre
  intro s o eq
  cases s <;> cases (List.cons.inj eq).1

/-- A place declared for a selected run lies below the path the run is at. -/
private theorem run_places {base suffix : SPath} {t : ChangedPlace}
    (mem : t ∈ ({ path := base ++ (SStep.index "*" :: suffix) } : ChangedPlace) :: (match suffix with
      | .index _ :: rest => [{ path := base ++ (SStep.index "*" :: rest) }]
      | _ => [])) : base <+: t.path ∧ t.above = none := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨List.prefix_append _ _, rfl⟩
  · split at mem
    · cases List.mem_singleton.mp mem
      exact ⟨List.prefix_append _ _, rfl⟩
    · cases mem

private theorem plain_place {r : RowRegion} {t : ChangedPlace}
    (plain : (∃ m, r.selection = .measure m) ∨ r.selection = .whole)
    (mem : t ∈ r.declaredPlaces) : r.changed [] = some t := by
  obtain ⟨path, selection, suffix⟩ := r
  rcases plain with ⟨m, eq⟩ | eq <;>
  · dsimp only at eq
    subst eq
    exact Option.mem_toList.mp mem

private theorem mem_either {c : Bool} {l r : List ChangedPlace} {t : ChangedPlace}
    (mem : t ∈ if c then l else r) : t ∈ l ∨ t ∈ r := by
  cases c with
  | true => exact .inl mem
  | false => exact .inr mem

private theorem run_place {r : RowRegion} {t : ChangedPlace} (measure : ∀ m, r.selection ≠ .measure m)
    (whole : r.selection ≠ .whole) (mem : t ∈ r.declaredPlaces) : r.path <+: t.path ∧ t.above = none := by
  obtain ⟨path, selection, suffix⟩ := r
  cases selection with
  | whole => exact absurd rfl whole
  | measure m => exact absurd rfl (measure m)
  | page i =>
    rcases List.mem_append.mp mem with mem | mem
    · exact run_places mem
    · have below := run_places mem
      exact ⟨(List.prefix_append _ _).trans below.1, below.2⟩
  | window part =>
    rcases mem_either (c := part == "last" || part == "next") mem with mem | mem
    · cases List.mem_singleton.mp mem
      exact ⟨List.prefix_append _ _, rfl⟩
    · exact run_places mem
  | interval | segment | all => exact run_places mem

/-- The fields and payloads a declared region starts with begin the path of
each place it declares. -/
theorem declared_prefix {r : RowRegion} {t : ChangedPlace} (mem : t ∈ r.declaredPlaces) {P : SPath}
    (static : ∀ x, SStep.index x ∉ P) (pre : P.map placeStep <+: r.region fun _ => none) : P <+: t.path := by
  rw [region_emptyStep] at pre
  obtain ⟨path, selection, suffix⟩ := r
  cases selection with
  | whole =>
    cases plain_place (.inr rfl) mem
    have whole : P.map placeStep <+: (path ++ suffix).map emptyStep ++ [] := by
      rw [List.append_nil, List.map_append]
      simpa only [List.append_nil] using pre
    exact place_prefix P (path ++ suffix) [] static (fun _ _ eq => by cases eq) whole
  | measure m =>
    have to := plain_place (.inl ⟨m, rfl⟩) mem
    simp only [RowRegion.changed] at to
    split at to
    · cases to
      dsimp only at pre
      rw [List.append_assoc] at pre
      refine place_prefix P path _ static ?_ pre
      intro s o eq
      cases s <;> cases (List.cons.inj eq).1
    · cases to
  | interval | page | segment | window | all =>
    exact (grouped static pre).trans (run_place (by simp) (by simp) mem).1

/-- Only a region that ends at a measure observes one, and the place it
declares is that measure's word. -/
theorem declared_measure {r : RowRegion} {t : ChangedPlace} (declares : t ∈ r.declaredPlaces) {m : String}
    (mem : ObservationStep.measure m ∈ r.region fun _ => none) : t.word = some m := by
  rw [region_emptyStep] at mem
  have off : ∀ p : SPath, ObservationStep.measure m ∉ p.map emptyStep := by
    intro p h
    obtain ⟨s, _, eq⟩ := List.mem_map.mp h
    cases s <;> cases eq
  obtain ⟨path, selection, suffix⟩ := r
  rcases List.mem_append.mp mem with first | last
  · rcases List.mem_append.mp first with here | here
    · exact absurd here (off _)
    cases selection with
    | whole => cases here
    | measure k =>
      cases List.mem_singleton.mp here
      have to := plain_place (.inl ⟨m, rfl⟩) declares
      simp only [RowRegion.changed] at to
      split at to
      · cases to
        rfl
      · cases to
    | interval | page | segment | window | all => cases List.mem_singleton.mp here
  · exact absurd last (off _)

theorem CutAt.measured {σ : StateSetting} {ty : σ.Ty} {o : ObservationPath} {steps : List RowStep}
    (cut : CutAt σ ty o steps) {i : Nat} (mem : RowStep.measure i ∈ steps) : ∃ m, ObservationStep.measure m ∈ o := by
  induction cut with
  | stop => cases mem
  | field _ _ ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    obtain ⟨m, found⟩ := ih mem
    exact ⟨m, List.mem_cons_of_mem _ found⟩
  | payload _ _ ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    obtain ⟨m, found⟩ := ih mem
    exact ⟨m, List.mem_cons_of_mem _ found⟩
  | measure => exact ⟨_, List.mem_cons_self⟩

private theorem static_any : ∀ P : SPath, (∀ x, SStep.index x ∉ P) → P.anyOffsets = P
  | [], _ => rfl
  | s :: P, static => by
    have tail := static_any P fun x h => static x (List.mem_cons_of_mem _ h)
    cases s with
    | index x => exact absurd List.mem_cons_self (static x)
    | field f => exact congrArg (SStep.field f :: ·) tail
    | payload v f => exact congrArg (SStep.payload v f :: ·) tail

private theorem any_prefix : ∀ P Q : SPath, (∀ x, SStep.index x ∉ P) → P <+: Q.anyOffsets → P <+: Q
  | [], _, _, _ => List.nil_prefix
  | s :: P, [], _, pre => by cases List.prefix_nil.mp pre
  | s :: P, t :: Q, static, pre => by
    obtain ⟨head, tail⟩ := List.cons_prefix_cons.mp pre
    have same : s = t := by
      cases t with
      | index y =>
        subst head
        exact absurd List.mem_cons_self (static "*")
      | field f => exact head
      | payload v f => exact head
    exact List.cons_prefix_cons.mpr ⟨same, any_prefix P Q (fun x h => static x (List.mem_cons_of_mem _ h)) tail⟩

/-- A place known from the root takes in the places below its path, or one
word of the window at its path. -/
theorem taken_path {t c : ChangedPlace} (plain : t.above = none) (took : t.takesIn c = true) :
    t.path.anyOffsets <+: c.known.anyOffsets ∧ (t.word = none ∨ (c.above = none ∧ t.word = c.word)) := by
  obtain ⟨p, word, above⟩ := t
  cases plain
  obtain ⟨q, other, R⟩ := c
  cases R with
  | none =>
    cases word with
    | none =>
      exact ⟨by simpa [ChangedPlace.takesIn, ChangedPlace.ownTakesIn, ChangedPlace.known] using took, .inl rfl⟩
    | some m =>
      have both : p.anyOffsets = q.anyOffsets ∧ some m = other := by
        simpa [ChangedPlace.takesIn, ChangedPlace.ownTakesIn] using took
      refine ⟨?_, .inr ⟨rfl, both.2⟩⟩
      change p.anyOffsets <+: q.anyOffsets
      rw [both.1]
      exact List.prefix_refl _
  | some R =>
    cases word with
    | none => exact ⟨by simpa [ChangedPlace.takesIn, ChangedPlace.known] using took, .inl rfl⟩
    | some m => simp [ChangedPlace.takesIn] at took

private theorem declared_plain {r : RowRegion} {t : ChangedPlace} (mem : t ∈ r.declaredPlaces) : t.above = none := by
  obtain ⟨path, selection, suffix⟩ := r
  cases selection with
  | whole =>
    cases plain_place (.inr rfl) mem
    rfl
  | measure m =>
    have to := plain_place (.inl ⟨m, rfl⟩) mem
    simp only [RowRegion.changed] at to
    split at to
    · cases to
      rfl
    · cases to
  | interval | page | segment | window | all => exact (run_place (by simp) (by simp) mem).2

/-- A region that observes a measure is the word of that measure at the region's
own path. -/
theorem measure_place {r : RowRegion} {t : ChangedPlace} (declares : t ∈ r.declaredPlaces) {m : String}
    (mem : ObservationStep.measure m ∈ r.region fun _ => none) :
    r.selection = .measure m ∧ t.path = r.path ∧ t.word = some m := by
  have word := declared_measure declares mem
  rw [region_emptyStep] at mem
  have off : ∀ p : SPath, ObservationStep.measure m ∉ p.map emptyStep := by
    intro p h
    obtain ⟨s, _, eq⟩ := List.mem_map.mp h
    cases s <;> cases eq
  obtain ⟨path, selection, suffix⟩ := r
  rcases List.mem_append.mp mem with first | last
  · rcases List.mem_append.mp first with here | here
    · exact absurd here (off _)
    cases selection with
    | whole => cases here
    | measure k =>
      cases List.mem_singleton.mp here
      have to := plain_place (.inl ⟨m, rfl⟩) declares
      simp only [RowRegion.changed] at to
      split at to
      · cases to
        exact ⟨rfl, rfl, rfl⟩
      · cases to
    | interval | page | segment | window | all => cases List.mem_singleton.mp here
  · exact absurd last (off _)

/-- A declared word at a path of fields and payloads takes in only itself. -/
theorem taken_word {t c : ChangedPlace} {m : String} (plain : t.above = none) (word : t.word = some m)
    (static : ∀ x, SStep.index x ∉ t.path) (took : t.takesIn c = true) :
    c.above = none ∧ c.word = some m ∧ c.path = t.path := by
  obtain ⟨p, _, _⟩ := t
  obtain ⟨q, other, R⟩ := c
  cases plain
  cases word
  cases R with
  | some R => simp [ChangedPlace.takesIn] at took
  | none =>
    have both : p.anyOffsets = q.anyOffsets ∧ some m = other := by
      simpa [ChangedPlace.takesIn, ChangedPlace.ownTakesIn] using took
    refine ⟨rfl, both.2.symm, ?_⟩
    have same : p = q.anyOffsets := (static_any p static).symm.trans both.1
    have len : p.length = q.length := by
      have := congrArg List.length same
      simpa [SPath.anyOffsets] using this
    exact ((any_prefix p q static (by rw [← same]; exact List.prefix_refl _)).eq_of_length len).symm

/-- Where a row path that ends at a measure follows a region, the region's own path is
one of fields and payloads, and the measure is the one the region names. -/
theorem route_of_seen {σ : StateSetting} {T : Type} {tc : TypeCells T} {Fit : T → Owned → Prop}
    {idx : String → Option Int} {val : Valuation} {m : String} {rest : ObservationPath} :
    ∀ (P : SPath) {ty : σ.Ty} {steps : List RowStep},
      RegionReads.Seen σ tc Fit idx val ty (P.map emptyStep ++ (.measure m :: rest))
        (steps.map (RowStep.toStepR (Ty := T))) →
      (∃ i, RowStep.measure i ∈ steps) → ∃ lead i t, steps = lead ++ [.measure i] ∧ MeasureRoute σ m ty P lead i t := by
  intro P
  induction P with
  | nil =>
    intro ty steps seen measured
    cases steps with
    | nil =>
      obtain ⟨_, mem⟩ := measured
      cases mem
    | cons step tail =>
      cases step with
      | field k =>
        change RegionReads.Seen _ _ _ _ _ _ (.measure m :: _) (.field k :: _) at seen
        cases seen
      | payload v k =>
        change RegionReads.Seen _ _ _ _ _ _ (.measure m :: _) (.payload v k :: _) at seen
        cases seen
      | measure k =>
        cases tail with
        | nil =>
          change RegionReads.Seen _ _ _ _ _ _ (.measure m :: _) [.measure k] at seen
          cases seen with
          | measure word words => exact ⟨[], k, ty, rfl, .here word words⟩
        | cons s ss =>
          change RegionReads.Seen _ _ _ _ _ _ (.measure m :: _) (.measure k :: _ :: _) at seen
          cases seen
  | cons s P ih =>
    intro ty steps seen measured
    obtain ⟨j, mem⟩ := measured
    cases steps with
    | nil => cases mem
    | cons step tail =>
      cases s with
      | index x =>
        change RegionReads.Seen _ _ _ _ _ _ (.missing :: _) _ at seen
        cases step <;> cases seen
      | field f =>
        change RegionReads.Seen _ _ _ _ _ _ (.field f :: _) _ at seen
        cases step with
        | field k =>
          change RegionReads.Seen _ _ _ _ _ _ _ (.field k :: _) at seen
          cases seen with
          | field atField more =>
            have inTail : RowStep.measure j ∈ tail := (List.mem_cons.mp mem).resolve_left (by simp)
            obtain ⟨lead, i, t, rfl, route⟩ := ih more ⟨j, inTail⟩
            exact ⟨.field k :: lead, i, t, rfl, .field atField route⟩
        | payload v k =>
          change RegionReads.Seen _ _ _ _ _ _ _ (.payload v k :: _) at seen
          cases seen
        | measure k =>
          change RegionReads.Seen _ _ _ _ _ _ _ (.measure k :: _) at seen
          cases seen
      | payload vn f =>
        change RegionReads.Seen _ _ _ _ _ _ (.payload vn f :: _) _ at seen
        cases step with
        | field k =>
          change RegionReads.Seen _ _ _ _ _ _ _ (.field k :: _) at seen
          cases seen
        | payload v k =>
          change RegionReads.Seen _ _ _ _ _ _ _ (.payload v k :: _) at seen
          cases seen with
          | payload variants index atField more =>
            have inTail : RowStep.measure j ∈ tail := (List.mem_cons.mp mem).resolve_left (by simp)
            obtain ⟨lead, i, t, rfl, route⟩ := ih more ⟨j, inTail⟩
            exact ⟨.payload v k :: lead, i, t, rfl, .payload variants index atField route⟩
        | measure k =>
          change RegionReads.Seen _ _ _ _ _ _ _ (.measure k :: _) at seen
          cases seen

/-- The row entry selected for a declared region that takes in the listed
place. Either its path of fields and payloads is at or above the place, or
the place is a measure's word and the entry ends at that measure. -/
theorem listed_entry {σ : StateSetting} {ty : σ.Ty} {region : RowRegion} {entry : List RowStep}
    {t change : ChangedPlace} (cut : CutAt σ ty (region.region fun _ => none) entry)
    (to : t ∈ region.declaredPlaces) (took : t.takesIn change = true) :
    (∃ P, PathAbove P change ∧ Lands σ ty P (entry.map RowStep.part)) ∨
      (change.above = none ∧ change.word.isSome = true ∧ ∃ i, RowStep.measure i ∈ entry) := by
  obtain ⟨below, word⟩ := taken_path (declared_plain to) took
  by_cases measured : ∃ i, RowStep.measure i ∈ entry
  · obtain ⟨i, mem⟩ := measured
    obtain ⟨m, seen⟩ := cut.measured mem
    have named := declared_measure to seen
    rcases word with empty | ⟨root, same⟩
    · rw [named] at empty
      cases empty
    exact .inr ⟨root, by rw [← same, named]; rfl, i, mem⟩
  · obtain ⟨P, static, front, lands⟩ := cut.lands fun i mem => measured ⟨i, mem⟩
    have first := (declared_prefix to static front).map fun
      | .index _ => SStep.index "*"
      | s => s
    change P.anyOffsets <+: t.path.anyOffsets at first
    rw [static_any P static] at first
    exact .inl ⟨P, ⟨static, any_prefix P change.known static (first.trans below)⟩, lands⟩

/-- Where another entry ends strictly above the measure, its path of fields and
payloads is at or above the listed place. -/
theorem listed_above {σ : StateSetting} {ty : σ.Ty} {region : RowRegion} {entry : List RowStep} {q : Path}
    {t change : ChangedPlace} (cut : CutAt σ ty (region.region fun _ => none) entry)
    (to : t ∈ region.declaredPlaces) (took : t.takesIn change = true)
    (pre : q <+: entry.map RowStep.part) (ne : q ≠ entry.map RowStep.part) :
    ∃ P, PathAbove P change ∧ Lands σ ty P q := by
  obtain ⟨steps, shorter, clean, same⟩ := cut.shorter pre ne
  rcases listed_entry shorter to took with ⟨P, path, lands⟩ | ⟨_, _, i, mem⟩
  · exact ⟨P, path, by rw [← same]; exact lands⟩
  · exact absurd mem (clean i)

/-- Formation compares each part a header lists of a parameter's referent with
the declaration (`HeaderInfo.partsDeclared`). -/
theorem kept_declared {σ : StateSetting} {h : HeaderInfo} {entering : State σ} {nexts : List (State σ)} {r : String}
    {d : FormalReads} {change : ChangedPlace} (kept : h.keptByNexts entering nexts = true)
    (formal : entering.formal? r = some d) (written : (r, change) ∈ h.writes)
    (part : change.whole = false) :
    placesListed (d.writes.flatMap (·.declaredPlaces)) [change] = true := by
  have asked := (Bool.and_eq_true_iff.1
    (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 kept).1).2).2).2
  have one := List.all_eq_true.1 asked (r, change) written
  dsimp only at one
  rw [part, Bool.false_or, formal, Option.all_some] at one
  exact one

section Header

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {nexts : List (State (R.setting src))} {st : State (R.setting src)} {r ver : String}
    {d : FormalReads}
    {change : ChangedPlace} {ty : (R.setting src).Ty} {store : Store} {p : Place}
    {base : Place} {keys : List Place}

/-- From a listed part of a parameter's referent to the entry of the ownership
row for it, by the comparison formation makes with the declaration. No statement of the body is located. -/
theorem FnRow.listed_declared (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (root : (st.applyAll acts).rootVer r = some ver) (type : (st.applyAll acts).tyOf ver = some ty)
    (held : captureTyped (R.setting src) ty d.mode store p (.ref base keys) = true)
    (kept : h.keptByNexts (st.applyAll acts) nexts = true) (written : (r, change) ∈ h.writes)
    (part : change.whole = false) :
    ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter ∧
      ((∃ P, PathAbove P change ∧ Lands (R.setting src) ty P b.path.below) ∨
        (change.above = none ∧ change.word.isSome = true ∧ ∃ i, RowStep.measure i ∈ b.path.steps)) := by
  have declared := kept_declared kept formal written part
  obtain ⟨t, member, took⟩ := List.any_eq_true.mp (List.all_eq_true.mp declared change List.mem_cons_self)
  obtain ⟨region, mem, to⟩ := List.mem_flatMap.mp member
  have listed := (header_formal H hg name into entry formal).1
  obtain ⟨b, found, write, param, selected, _⟩ :=
    row.selected_static H hg listed name r d ver ty formal root type region mem store p _ held (fun _ => none)
  have cut : CutAt (R.setting src) ty (region.region fun _ => none) b.path.steps := selected
  exact ⟨b, found, write, param, listed_entry cut to took⟩

/-- A listed measure that the row names alone, with the way the row's own path
goes in the type of the parameter. -/
def TypedWord (R : Reader) (src : SourceProgram) (body : Body R.BodyTy) (d : FormalReads) (ty : (R.setting src).Ty)
    (c : ChangedPlace) : Prop :=
  ∃ k e lead i t b suffix, Isolated (R.setting src) body.row d ty c k e lead i t ∧
    (d.parameter, b, BindMode.ref) ∈ body.params ∧ R.ownType src ty = some b ∧
    RegionReads.PathTyped (R.cells src) b (lead.map RowStep.toStepR ++ .measure i :: suffix)

/-- The row's entries for the parts a header lists of one parameter. An entry for
one element or for the last slot of a window is above the window's words, since
its path ends at the window. -/
theorem FnRow.parts_declared (row : FnRow R w src g body) (H : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (root : (st.applyAll acts).rootVer r = some ver) (type : (st.applyAll acts).tyOf ver = some ty) {c : Held}
    (held : captureTyped (R.setting src) ty d.mode store p c = true)
    (kept : h.keptByNexts (st.applyAll acts) nexts = true) (written : r ∈ h.overlayRoots)
    (part : (h.placesOf r).any ChangedPlace.whole = false) :
    PartsDeclared body.row d ty (TypedWord R src body d ty) (h.placesOf r) := by
  have single := Writes.capture_mode held
  have listed := (header_formal H.static hg name into entry formal).1
  -- The entry selected for the region that takes in one listed part.
  have selects : ∀ change ∈ h.placesOf r, ∃ region : RowRegion, ∃ t ∈ region.declaredPlaces,
      t.takesIn change = true ∧ ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter ∧
        CutSelects (R.setting src) ty c (region.region fun _ => none) b.path ∧
        (d.mode = none → ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧
          RegionReads.Seen (R.setting src) (R.cells src) (RegionReads.Shaped (R.cells src)) (fun _ => some 0) (fun _ => 0) ty
            (region.region fun _ => none) (b.path.steps.map (RowStep.toStepR (Ty := R.BodyTy))) ∧
          ∃ ts, RegionReads.PathTyped (R.cells src) t ts ∧
            b.path.steps.map (RowStep.toStepR (Ty := R.BodyTy)) <+: ts) := by
    intro change member
    obtain ⟨⟨name', place⟩, inList, eq⟩ := List.mem_map.mp member
    obtain ⟨inWrites, same⟩ := List.mem_filter.mp inList
    have eq : place = change := eq
    have same : name' = r := eq_of_beq same
    rw [eq, same] at inWrites
    have declared := kept_declared kept formal inWrites
      (Bool.eq_false_iff.mpr (List.any_eq_false.mp part change member))
    obtain ⟨t, found, took⟩ := List.any_eq_true.mp (List.all_eq_true.mp declared change List.mem_cons_self)
    obtain ⟨region, mem, to⟩ := List.mem_flatMap.mp found
    exact ⟨region, t, to, took, row.written_route H.static hg listed name formal root type mem held⟩
  constructor
  · obtain ⟨⟨name', change⟩, inWrites, same⟩ :=
      List.mem_map.mp (List.mem_eraseDups.mp (List.mem_filter.mp written).1)
    have same : name' = r := same
    have member : change ∈ h.placesOf r := List.mem_map.mpr
      ⟨(name', change), List.mem_filter.mpr ⟨inWrites, beq_iff_eq.mpr same⟩, rfl⟩
    obtain ⟨_, _, _, _, b, inRow, write, param, _⟩ := selects change member
    exact ⟨b, inRow, write, param⟩
  · intro mode
    by_cases whole : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []
    · exact .inl whole
    refine .inr fun change member => ?_
    obtain ⟨region, t, to, took, b, inRow, write, param, selected, _⟩ := selects change member
    rw [mode] at single
    cases c with
    | owned => cases held
    | ref => cases single
    | range base es keys =>
      have either : b.path.steps = [] ∨ ∃ m rest, region.region (fun _ => none) = .measure m :: rest := selected
      obtain ⟨m, rest, eq⟩ := either.resolve_left fun empty => whole ⟨b, inRow, write, param, empty⟩
      obtain ⟨sel, path, word⟩ := measure_place to (m := m) (by rw [eq]; exact List.mem_cons_self)
      have empty : region.path = [] := by
        rw [region_emptyStep] at eq
        cases steps : region.path with
        | nil => rfl
        | cons s P =>
          rw [steps] at eq
          have head := (List.cons.inj eq).1
          cases s <;> cases head
      rw [empty] at path
      obtain ⟨above, word', path'⟩ := taken_word (declared_plain to) word (by rw [path]; simp) took
      exact ⟨above, by rw [word']; rfl, path'.trans path⟩
  · intro mode change member
    obtain ⟨region, t, to, took, b, inRow, write, param, selected, route⟩ := selects change member
    rw [mode] at single
    cases c with
    | owned => cases held
    | range => cases single
    | ref base keys =>
      have cut : CutAt (R.setting src) ty (region.region fun _ => none) b.path.steps := selected
      rcases listed_entry cut to took with ⟨P, path, lands⟩ | ⟨_, _, i, measured⟩
      · exact .inl ⟨P, path, b, inRow, write, param, lands⟩
      by_cases shared : ∃ other ∈ body.row, other.cat = .writes ∧ other.path.param = d.parameter ∧
          other.path.below <+: b.path.below ∧ other.path.below ≠ b.path.below
      · obtain ⟨other, inRow', write', param', pre, ne⟩ := shared
        obtain ⟨P, path, lands⟩ := listed_above cut to took pre ne
        exact .inl ⟨P, path, other, inRow', write', param', lands⟩
      obtain ⟨m, observed⟩ := cut.measured measured
      obtain ⟨sel, path, word⟩ := measure_place to observed
      obtain ⟨b0, decl, seen, ts, typed, ⟨suffix, whole⟩⟩ :=
        route (Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp mode))
      rw [region_emptyStep, sel, List.append_assoc] at seen
      obtain ⟨lead, i, u, steps, goes⟩ := route_of_seen region.path seen ⟨i, measured⟩
      obtain ⟨above, word', path'⟩ := taken_word (declared_plain to) word (by rw [path]; exact goes.static) took
      refine .inr ⟨m, b, lead, i, u, b0, suffix, ⟨inRow, write, param, above, word', steps, ?_, ?_⟩, decl,
        owned_referent H free row hg listed name formal root type decl, ?_⟩
      · rw [path', path]
        exact goes
      · intro f hf cat same pre
        exact Classical.byContradiction fun ne => shared ⟨f, hf, cat, same, pre, ne⟩
      · rw [← whole, steps, List.map_append, List.append_assoc] at typed
        exact typed

end Header

end Kernel.ReferentVersions
