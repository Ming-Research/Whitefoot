module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayPaths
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
    (pre : P.map placeStep <+: path.map emptyStep ++ [.group sel] ++ suffix.map emptyStep) :
    P <+: path ++ (SStep.index "*" :: suffix) := by
  rw [List.append_assoc] at pre
  refine (place_prefix P path _ static ?_ pre).trans (List.prefix_append _ _)
  intro s o eq
  cases s <;> cases (List.cons.inj eq).1

/-- The fields and payloads a declared region starts with begin the path of
the place it writes. -/
theorem changed_prefix {r : RowRegion} {t : ChangedPlace} (to : r.changed [] = some t) {P : SPath}
    (static : ∀ x, SStep.index x ∉ P) (pre : P.map placeStep <+: r.region fun _ => none) : P <+: t.path := by
  rw [region_emptyStep] at pre
  obtain ⟨path, selection, suffix⟩ := r
  cases selection with
  | whole =>
    cases to
    have whole : P.map placeStep <+: (path ++ suffix).map emptyStep ++ [] := by
      rw [List.append_nil, List.map_append]
      simpa only [List.append_nil] using pre
    exact place_prefix P (path ++ suffix) [] static (fun _ _ eq => by cases eq) whole
  | measure m =>
    simp only [RowRegion.changed] at to
    split at to
    · cases to
      dsimp only at pre
      rw [List.append_assoc] at pre
      refine place_prefix P path _ static ?_ pre
      intro s o eq
      cases s <;> cases (List.cons.inj eq).1
    · cases to
  | interval lo hi => cases to; exact grouped static pre
  | page i => cases to; exact grouped static pre
  | segment i => cases to; exact grouped static pre
  | window part => cases to; exact grouped static pre
  | all => cases to; exact grouped static pre

/-- Only a region that ends at a measure observes one, and the place it
writes is that measure's word. -/
theorem changed_measure {r : RowRegion} {t : ChangedPlace} (to : r.changed [] = some t) {m : String}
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

private theorem changed_plain {r : RowRegion} {t : ChangedPlace} (to : r.changed [] = some t) : t.above = none := by
  obtain ⟨path, selection, suffix⟩ := r
  cases selection with
  | measure m =>
    simp only [RowRegion.changed] at to
    split at to
    · cases to
      rfl
    · cases to
  | whole | interval | page | segment | window | all =>
    cases to
    rfl

/-- The row entry selected for a declared region that takes in the listed
place. Either its path of fields and payloads is at or above the place, or
the place is a measure's word and the entry ends at that measure. -/
theorem listed_entry {σ : StateSetting} {ty : σ.Ty} {region : RowRegion} {entry : List RowStep}
    {t change : ChangedPlace} (cut : CutAt σ ty (region.region fun _ => none) entry)
    (to : region.changed [] = some t) (took : t.takesIn change = true) :
    (∃ P, PathAbove P change ∧ Lands σ ty P (entry.map RowStep.part)) ∨
      (change.above = none ∧ change.word.isSome = true ∧ ∃ i, RowStep.measure i ∈ entry) := by
  obtain ⟨below, word⟩ := taken_path (changed_plain to) took
  by_cases measured : ∃ i, RowStep.measure i ∈ entry
  · obtain ⟨i, mem⟩ := measured
    obtain ⟨m, seen⟩ := cut.measured mem
    have named := changed_measure to seen
    rcases word with empty | ⟨root, same⟩
    · rw [named] at empty
      cases empty
    exact .inr ⟨root, by rw [← same, named]; rfl, i, mem⟩
  · obtain ⟨P, static, front, lands⟩ := cut.lands fun i mem => measured ⟨i, mem⟩
    have first := (changed_prefix to static front).map fun
      | .index _ => SStep.index "*"
      | s => s
    change P.anyOffsets <+: t.path.anyOffsets at first
    rw [static_any P static] at first
    exact .inl ⟨P, ⟨static, any_prefix P change.known static (first.trans below)⟩, lands⟩

section Header

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r ver : String} {d : FormalReads}
    {change : ChangedPlace} {ty : (R.setting src).Ty} {store : Store} {p : Place}
    {base : Place} {keys : List Place}

/-- From a listed place that the declaration takes in to the entry of the
ownership row for it. No statement of the body is located. -/
theorem FnRow.listed_declared (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (root : (st.applyAll acts).rootVer r = some ver) (type : (st.applyAll acts).tyOf ver = some ty)
    (held : captureTyped (R.setting src) ty d.mode store p (.ref base keys) = true)
    (declared : placesListed (d.writes.filterMap (·.changed [])) [change] = true) :
    ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter ∧
      ((∃ P, PathAbove P change ∧ Lands (R.setting src) ty P b.path.below) ∨
        (change.above = none ∧ change.word.isSome = true ∧ ∃ i, RowStep.measure i ∈ b.path.steps)) := by
  obtain ⟨t, member, took⟩ := List.any_eq_true.mp (List.all_eq_true.mp declared change List.mem_cons_self)
  obtain ⟨region, mem, to⟩ := List.mem_filterMap.mp member
  have listed := (header_formal H hg name into entry formal).1
  obtain ⟨b, found, write, param, selected, _⟩ :=
    row.selected_static H hg listed name r d ver ty formal root type region mem store p _ held (fun _ => none)
  have cut : CutAt (R.setting src) ty (region.region fun _ => none) b.path.steps := selected
  exact ⟨b, found, write, param, listed_entry cut to took⟩

end Header

end Kernel.ReferentVersions
