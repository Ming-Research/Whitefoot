module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayCuts
public import Whitefoot.DescribeProof.ReferentVersions.ReturnFields

/-! # Typed cuts from a declared path above each listed change (#2263)

A header lists a change below a path of fields and payloads that the
function declares to write. Take the shortest such path that leads to a
changed part. Nothing above it is listed, so the entering and the incoming
version have the same tags on the way and both have a value of one type there.
The declaration compares the incoming part with the store.

A payload of a variant that the entering version does not hold leads to no
part. No replacement is needed for it.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.HeaderPlaces DescribeProof

variable {σ : StateSetting} {idx : String → Option Int}

/-- Versions that differ only at the named places take the same tags on
the way to a path with no named place strictly above it. -/
theorem tags_same {N R : PlaceSet} {a b : Owned} (diff : DiffersAt N R a b) :
    ∀ q : Path, (∀ r, r <+: q → r ≠ q → ¬ N (tagsTo (some a) r)) →
      tagsTo (some b) q = tagsTo (some a) q := by
  induction diff with
  | named here =>
    intro q off
    cases q with
    | nil => rfl
    | cons i q => exact absurd here (off [] List.nil_prefix (List.cons_ne_nil _ _).symm)
  | same => exact fun _ _ => rfl
  | @parts N R hp t ps qs _ one _ ih =>
    intro q off
    cases q with
    | nil => rfl
    | cons i q =>
      rw [tagsTo_agg, tagsTo_agg]
      congr 1
      cases q with
      | nil => rfl
      | cons j q =>
        have clear : ¬ N [(some t, i)] := fun h => off [i] ⟨j :: q, rfl⟩ (by simp) h
        cases left : (ps.get? i).join with
        | none => rw [(one i clear).mp left]
        | some u =>
          cases right : (qs.get? i).join with
          | none => exact absurd (left.symm.trans ((one i clear).mpr right)) (by simp)
          | some v =>
            exact ih i u v left right (j :: q) fun r pre ne here =>
              off (i :: r) (List.cons_prefix_cons.mpr ⟨rfl, pre⟩) (fun eq => ne (List.cons.inj eq).2) (by
                rw [tagsTo_agg, left]
                exact here)

/-- A prefix of the tagged steps to a path is the tagged steps to a prefix. -/
theorem tags_prefix {w : Option Owned} {p : Path} {s1 s2 : Tagged} (eq : tagsTo w p = s1 ++ s2) :
    ∃ q, q <+: p ∧ tagsTo w q = s1 := by
  have split := tagsTo_append (p.take s1.length) w (p.drop s1.length)
  rw [List.take_append_drop, eq] at split
  have len : s1.length = (tagsTo w (p.take s1.length)).length := by
    have a := congrArg List.length (tagsTo_numbers (p.take s1.length) w)
    have b := congrArg List.length eq
    have c := congrArg List.length (tagsTo_numbers p w)
    rw [List.length_map] at a c
    rw [List.length_take] at a
    rw [List.length_append] at b
    omega
  exact ⟨_, List.take_prefix _ _, (List.append_inj split len).1.symm⟩

/-- In a value of the type, the tags of a path of fields and payloads
decide the walk. The part they lead to is present. -/
theorem walk_of_tags (laws : StateLaws σ) {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (steps : TagSteps σ projected ty P s t) :
    (∀ x, SStep.index x ∉ P) → ∀ (w : Owned) (q : Path), σ.typed w ty = true →
      s = tagsTo (some w) q → walkPath σ idx w ty P = some (q, t) := by
  induction steps with
  | here =>
    intro _ w q _ eq
    cases q with
    | nil => rfl
    | cons i q => simp [tagsTo] at eq
  | @field projected ty el t f g i rest s hf _ ih =>
    intro static w q typed eq
    cases q with
    | nil => simp [tagsTo] at eq
    | cons j q =>
      rw [tagsTo_cons] at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      obtain rfl := (Prod.mk.inj head).2
      have part : ObservationStep.part σ w ty (.field f) = some ([i], el) := by
        simp [ObservationStep.part, hf]
      obtain ⟨a, held⟩ := Option.isSome_iff_exists.mp (laws.part_present ty el w _ _ typed part)
      have next := ObligationProblem.part_typed laws typed part held
      rw [Option.bind_some, held] at tail
      have first : walkPath σ idx w ty [.field f] = some ([i], el) := by
        simp [walkPath, hf, held]
      exact HeldReferences.walk_append [.field f] rest w a ty el t [i] q first held
        (ih (fun x h => static x (List.mem_cons_of_mem _ h)) a q next tail)
  | @payload projected ty el t vn f vs n i rest s hv hf hn _ ih =>
    intro static w q typed eq
    cases q with
    | nil => simp [tagsTo] at eq
    | cons j q =>
      rw [tagsTo_cons] at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      obtain ⟨tag, rfl⟩ := Prod.mk.inj head
      rw [Option.bind_some] at tag
      have part : ObservationStep.part σ w ty (.payload vn f) = some ([i], el) := by
        simp [ObservationStep.part, hv, hf, hn, ← tag]
      obtain ⟨a, held⟩ := Option.isSome_iff_exists.mp (laws.part_present ty el w _ _ typed part)
      have next := ObligationProblem.part_typed laws typed part held
      rw [Option.bind_some, held] at tail
      have first : walkPath σ idx w ty [.payload vn f] = some ([i], el) := by
        simp [walkPath, hv, hf, hn, ← tag, held]
      exact HeldReferences.walk_append [.payload vn f] rest w a ty el t [i] q first held
        (ih (fun x h => static x (List.mem_cons_of_mem _ h)) a q next tail)
  | index => exact fun static => absurd List.mem_cons_self (static _)

/-- A path of fields and payloads at or above a changed place. -/
structure PathAbove (P : SPath) (c : ChangedPlace) : Prop where
  static : ∀ x, SStep.index x ∉ P
  above : P <+: c.known

private theorem steps_above {projected : Bool} {ty t : σ.Ty} {P Q : SPath} {s : Tagged}
    (steps : TagSteps σ projected ty Q s t) (pre : P <+: Q) :
    ∃ s1 s2 u, s = s1 ++ s2 ∧ TagSteps σ projected ty P s1 u := by
  obtain ⟨T, rfl⟩ := pre
  obtain ⟨s1, s2, u, eq, first, _⟩ := TagSteps.split P steps
  exact ⟨s1, s2, u, eq, first⟩

private theorem steps_more {projected : Bool} {ty : σ.Ty} {P : SPath} {s b : Tagged}
    (found : ∃ s1 s2 u, s = s1 ++ s2 ∧ TagSteps σ projected ty P s1 u) :
    ∃ s1 s2 u, s ++ b = s1 ++ s2 ∧ TagSteps σ projected ty P s1 u := by
  obtain ⟨s1, s2, u, rfl, steps⟩ := found
  exact ⟨s1, s2 ++ b, u, List.append_assoc _ _ _, steps⟩

private theorem before_index {P Q : SPath} {x : String} (static : ∀ x, SStep.index x ∉ P)
    (last : Q.getLast? = some (.index x)) (pre : P <+: Q) : P <+: Q.dropLast := by
  obtain ⟨T, rfl⟩ := pre
  by_cases empty : T = []
  · subst T
    rw [List.append_nil] at last
    exact absurd (List.mem_of_getLast? last) (static x)
  · rw [List.dropLast_append_of_ne_nil empty]
    exact List.prefix_append _ _

private theorem own_steps {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {P : SPath} {s : Tagged}
    (static : ∀ x, SStep.index x ∉ P) (pre : P <+: c.path)
    (named : TagNames σ c projected ty s ∨ TagRooms σ c projected ty s) :
    ∃ s1 s2 u, s = s1 ++ s2 ∧ TagSteps σ projected ty P s1 u := by
  rcases named with names | rooms
  · cases names with
    | part _ _ steps => exact steps_above steps pre
    | slots _ last steps _ _ => exact steps_more (steps_above steps (before_index static last pre))
    | word _ _ steps _ => exact steps_more (steps_above steps pre)
  · cases rooms with
    | room _ _ steps _ _ _ => exact steps_more (steps_above steps pre)

/-- Every named part or slot sequence of a listed place lies below the
declared path, also where the place is only known by a prefix. -/
theorem PathAbove.steps {c : ChangedPlace} {projected : Bool} {ty : σ.Ty} {P : SPath} {s : Tagged}
    (path : PathAbove P c)
    (named : FromEach σ (TagNames σ c) c projected ty s ∨ FromEach σ (TagRooms σ c) c projected ty s) :
    ∃ s1 s2 u, s = s1 ++ s2 ∧ TagSteps σ projected ty P s1 u := by
  have pre := path.above
  unfold ChangedPlace.known at pre
  unfold FromEach at named
  cases tail : c.above with
  | none =>
    simp only [tail, Option.getD_none] at named pre
    exact own_steps path.static pre named
  | some R =>
    simp only [tail, Option.getD_some] at named pre
    have found : ∃ T s1 t r, TagSteps σ projected ty (R ++ T) s1 t ∧ s = s1 ++ r := by
      rcases named with ⟨T, s1, t, r, steps, _, eq⟩ | ⟨T, s1, t, r, steps, _, eq⟩
      · exact ⟨T, s1, t, r, steps, eq⟩
      · exact ⟨T, s1, t, r, steps, eq⟩
    obtain ⟨T, s1, t, r, steps, rfl⟩ := found
    exact steps_more (steps_above steps (pre.trans (List.prefix_append _ _)))

/-- A row entry selects the parts that the path of fields and payloads
leads to, whichever variants a value holds. -/
def Lands (σ : StateSetting) (ty : σ.Ty) (P : SPath) (q : Path) : Prop :=
  ∀ projected s t, TagSteps σ projected ty P s t → s.map Prod.snd = q

/-- Each listed change has a declared path at or above it. An entry that
names only a measure is no such path. -/
def DeclaredAbove (row : List RowEntry) (d : FormalReads) (ty : σ.Ty) (cs : List ChangedPlace) : Prop :=
  ∀ c ∈ cs, ∃ P, PathAbove P c ∧ ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧
    Lands σ ty P e.path.below

/-- What the row says of the listed parts of a parameter: an ordinary referent
has a declared path above each, and the row of a range writes it whole. -/
structure PartsDeclared (row : List RowEntry) (d : FormalReads) (ty : σ.Ty) (cs : List ChangedPlace) : Prop where
  written : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ (d.mode.isSome = true → e.path.steps = [])
  above : d.mode.isSome = false → DeclaredAbove row d ty cs

/-- The observation of a step that reads no position. A subscript is no
step of a declared path of fields and payloads. -/
def placeStep : SStep → ObservationStep
  | .field f => .field f
  | .payload v f => .payload v f
  | .index _ => .every

/-- The row steps of a declared region that name no measure come from a
path of fields and payloads at the start of the region. -/
theorem CutAt.lands {ty : σ.Ty} {o : ObservationPath} {steps : List RowStep}
    (cut : CutAt σ ty o steps) (fields : ∀ i, RowStep.measure i ∉ steps) :
    ∃ P : SPath, (∀ x, SStep.index x ∉ P) ∧ P.map placeStep <+: o ∧ Lands σ ty P (steps.map RowStep.part) := by
  induction cut with
  | stop =>
    refine ⟨[], by simp, List.nil_prefix, ?_⟩
    intro _ s t h
    cases h
    rfl
  | @field ty f i el o steps atField _ ih =>
    obtain ⟨P, static, pre, lands⟩ := ih fun i h => fields i (List.mem_cons_of_mem _ h)
    refine ⟨.field f :: P, by simpa using static, ?_, ?_⟩
    · rw [List.map_cons]
      exact List.cons_prefix_cons.mpr ⟨rfl, pre⟩
    intro _ s t h
    cases h with
    | field hf rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans hf))
      exact congrArg (i :: ·) (lands _ _ _ rest)
  | @payload ty v f tag i el o steps atField _ ih =>
    obtain ⟨P, static, pre, lands⟩ := ih fun i h => fields i (List.mem_cons_of_mem _ h)
    refine ⟨.payload v f :: P, by simpa using static, ?_, ?_⟩
    · rw [List.map_cons]
      exact List.cons_prefix_cons.mpr ⟨rfl, pre⟩
    intro _ s t h
    cases h with
    | payload _ hf _ rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans hf))
      exact congrArg (i :: ·) (lands _ _ _ rest)
  | measure => exact absurd List.mem_cons_self (fields _)

variable {row : List RowEntry} {d : FormalReads} {ty : σ.Ty} {base : Place} {keys : List Place}
  {s : Store} {o y : Owned} {cs : List ChangedPlace}

/-- The incoming version and the store are compared only at the declared
cut itself, so another parameter may have changed the store beside it. -/
theorem listed_typed_cut (laws : StateLaws σ) (mode : d.mode.isSome = false)
    (old : σ.typed o ty = true) (new : σ.typed y ty = true)
    (declared : DeclaredAbove row d ty cs)
    (agrees : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e (.ref base keys) (some y))
    (differs : DiffersAt (namedAt σ cs false ty) (roomsAt σ cs false ty) o y) :
    ∀ (n : Nat) (p : Path), p.length < n →
      (namedAt σ cs false ty (tagsTo (some o) p) ∨ roomsAt σ cs false ty (tagsTo (some o) p)) →
      ∃ q, TypedCut σ row d ty (.ref base keys) o s q ∧ q <+: p
  | 0, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, p, lt, here => by
    have listed : ∃ c ∈ cs, ∃ s1 s2, tagsTo (some o) p = s1 ++ s2 ∧
        (FromEach σ (TagNames σ c) c false ty s1 ∨ FromEach σ (TagRooms σ c) c false ty s1) := by
      rcases here with ⟨c, hc, s1, s2, eq, names⟩ | ⟨c, hc, rooms⟩
      · exact ⟨c, hc, s1, s2, eq, .inl names⟩
      · exact ⟨c, hc, _, [], (List.append_nil _).symm, .inr rooms⟩
    obtain ⟨c, hc, s1, s2, eq, names⟩ := listed
    obtain ⟨P, path, e, mem, cat, param, lands⟩ := declared c hc
    obtain ⟨t1, t2, u, rfl, steps⟩ := path.steps names
    rw [List.append_assoc] at eq
    obtain ⟨q, pre, tags⟩ := tags_prefix eq
    by_cases higher : ∃ r, r <+: q ∧ r ≠ q ∧ namedAt σ cs false ty (tagsTo (some o) r)
    · obtain ⟨r, le, ne, named⟩ := higher
      have short : r.length < q.length :=
        Nat.lt_of_le_of_ne le.length_le fun same => ne (le.eq_of_length same)
      have bound := pre.length_le
      obtain ⟨cut, typed, under⟩ := listed_typed_cut laws mode old new declared agrees differs n r
        (by omega) (.inl named)
      exact ⟨cut, typed, under.trans (le.trans pre)⟩
    have same := tags_same differs q fun r le ne named => higher ⟨r, le, ne, named⟩
    have first := walk_of_tags (idx := fun _ => none) laws steps path.static o q old tags.symm
    have last := walk_of_tags (idx := fun _ => none) laws steps path.static y q new (same.trans tags).symm
    have atCut : q = e.path.below := by
      rw [← lands _ _ _ steps, ← tags, tagsTo_numbers]
    obtain ⟨clear, _, a, held, _⟩ := StateProof.walk_reaches laws old first
    obtain ⟨_, _, b, found, fits⟩ := StateProof.walk_reaches laws new last
    have cutPath : CutPath e (.ref base keys) q (base.below q) := ⟨atCut, rfl⟩
    have stored := (agrees_entry s e (.ref base keys) q _ cutPath).trans (agrees e mem cat param q _ cutPath).symm
    refine ⟨q, ⟨⟨e, mem, cat, param, _, cutPath⟩, fun _ => ⟨clear, b, ?_, ?_⟩⟩, pre⟩
    · rw [stored, Option.bind_some, found]
    · exact fits_path (ReferencesSelect.leads_of_walk _ _ _ _ _ first) (Option.isSome_iff_exists.mpr ⟨a, held⟩) fits

/-- The replacement part of a header's cuts. On the entering edge the
incoming version is the entering one, so `differs` is `DiffersAt.same`. -/
theorem overlay_changes (laws : StateLaws σ) {alive : String → Prop} {before : Store} {r : String} {m : Owned}
    (mode : d.mode.isSome = false) (tracked : Tracked row alive r d)
    (entered : ValueAt σ row alive before r d ty (.ref base keys) (some o))
    (incoming : ValueAt σ row alive s r d ty (.ref base keys) (some y))
    (declared : DeclaredAbove row d ty cs)
    (differs : DiffersAt (namedAt σ cs d.mode.isSome ty) (roomsAt σ cs d.mode.isSome ty) o y) :
    ∀ p, HeaderChange (namedAt σ cs d.mode.isSome ty) (roomsAt σ cs d.mode.isSome ty) o m p →
      ∃ q, TypedCut σ row d ty (.ref base keys) o s q ∧ q <+: p := by
  have old := entered.base tracked
  have new := incoming.base tracked
  rw [mode] at old new differs ⊢
  intro p change
  exact listed_typed_cut laws mode (old o rfl) (new y rfl) declared incoming.agrees differs (p.length + 1) p
    (Nat.lt_succ_self _) (change.imp And.left And.left)

end Kernel.ReferentVersions
