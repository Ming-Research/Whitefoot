module

public import Whitefoot.DescribeProof.HeldReferences.HeaderPaths
public import Whitefoot.DescribeProof.WaysKept.MapNumbers
public import Whitefoot.StateProof.Header.HeldPlaces

/-! # Recovering the map named by a number lookup -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.HeaderPlaces

variable {σ : StateSetting} {word : EntriesWord} {path pre : SPath}
  {src : RangeSource} {base : Option Place} {parent capture : Option Held}
  {rt t : Option σ.Ty} {version : Option Owned}

theorem number_base (hit : src.numberAtMap σ base parent capture t rt version path = some word) :
    base = some word.map := by
  unfold RangeSource.numberAtMap at hit
  obtain ⟨g, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨z, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit
  · obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨w, saved, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj e
    cases base with
    | none => cases saved
    | some p => rw [(Kernel.WaysKept.MapPaths.saved_at saved).1]
  · obtain ⟨w, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, eq, hit⟩ := Option.bind_eq_some_iff.mp hit
    have addr := eq_of_beq (of_guard_some eq)
    cases parent <;> simp [Option.bind_eq_some_iff] at hit <;> grind

private theorem guard_exists (P : Prop) [Decidable P] :
    (∃ x, (guard P : Option Unit) = some x) ↔ P := by
  by_cases ok : P <;> simp [guard, ok]

/-- A number found at a map that is no captured selection is one of the map's own table. -/
theorem number_at_table (hit : src.numberAtMap σ base none capture t rt version path = some word) :
    src.projection.isSome = false ∧ ∃ x, version = some x ∧ word.inMap x = true := by
  obtain rfl := number_base hit
  cases capture with
  | none => simp [RangeSource.numberAtMap] at hit
  | some cap =>
  cases t with
  | none => simp [RangeSource.numberAtMap] at hit
  | some u =>
  cases rt with
  | none => simp [RangeSource.numberAtMap] at hit
  | some root =>
  cases version with
  | none => simp [RangeSource.numberAtMap] at hit
  | some x =>
  cases empty : path.isEmpty with
  | true =>
    cases saved : EntriesWord.saved σ (some word.map) none (some root) cap with
    | none => simp [RangeSource.numberAtMap, empty, saved] at hit
    | some z =>
      simp [RangeSource.numberAtMap, empty, saved, Option.bind_eq_some_iff, guard_exists] at hit
      obtain ⟨proj, _, valid, rfl⟩ := hit
      exact ⟨by simp [proj], x, rfl, valid⟩
  | false =>
    cases view : EntriesWord.ofView σ u cap path with
    | none => simp [RangeSource.numberAtMap, empty, view] at hit
    | some z =>
      simp [RangeSource.numberAtMap, empty, view, Option.bind_eq_some_iff, guard_exists] at hit
      obtain ⟨proj, _, _, valid, rfl⟩ := hit
      exact ⟨by simp [proj], x, rfl, valid⟩

/-- The number of a formal's own run is of a map that lies in none of the run's elements. -/
theorem own_apart {g : Held} (nil : path = [])
    (hit : src.numberAtMap σ base (some g) capture t rt version path = some word) : g.holds word.map = false := by
  unfold RangeSource.numberAtMap at hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit
  · obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨w, saved, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj e
    cases base with
    | none => cases saved
    | some p =>
      refine Bool.eq_false_iff.mpr fun inside => ?_
      have under := holds_word (q := word.place) (ks := word.keys) rfl inside
      rw [Kernel.WaysKept.MapPaths.saved_apart saved] at under
      cases under
  · next no => exact absurd (List.isEmpty_iff.mpr nil) no

/-- A number found in a version, but for one of a captured selection itself, is in the
table of the map that the version has at some path. -/
theorem number_table (hit : src.number σ base parent capture t rt version path pre = some word)
    (own : pre = [] → ∀ g, parent = some g → path = [] ∧ g.holds word.map = true) :
    src.projection.isSome = parent.isSome ∧ ∃ q x, partPlace base parent q = some word.map ∧
      version.bind (·.at? q) = some x ∧ word.inMap x = true := by
  unfold RangeSource.number RangeSource.numberUnder at hit
  rcases orElse_cases hit with first | below
  · unfold RangeSource.numberFor at first
    split at first
    · next empty =>
      obtain rfl : parent = none := by
        cases parent with
        | none => rfl
        | some g =>
          obtain ⟨nil, inside⟩ := own (List.isEmpty_iff.mp empty) g rfl
          exact absurd inside (Bool.eq_false_iff.mp (own_apart nil first))
      have base := number_base first
      obtain ⟨proj, x, value, valid⟩ := number_at_table first
      refine ⟨proj, [], x, ?_, ?_, valid⟩
      · rw [base]
        simp [partPlace, Place.below]
      · rw [value]
        exact Writes.at_nil x
    obtain ⟨_, same, h⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, value, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨q, el⟩, _, ok⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨_, x, at_, valid⟩ := number_at_table ok
    exact ⟨eq_of_beq (of_guard_some same), q, x, number_base ok, by rw [value]; exact at_, valid⟩
  · obtain ⟨_, same, h⟩ := Option.bind_eq_some_iff.mp below
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, value, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨q, w, el⟩, mem, ok⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨_, x, at_, valid⟩ := number_at_table ok
    obtain rfl := Option.some.inj at_
    exact ⟨eq_of_beq (of_guard_some same), q, _, number_base ok,
      by rw [value]; exact (StateProof.HeaderPlaces.valuesBelow_tags mem).1, valid⟩

theorem part_lands {projection : Option String} {p : Place} {q : Path} (proj : projection.isSome = parent.isSome)
    (at_ : partPlace base parent q = some p) : LandsFrom projection base parent p q := by
  cases parent with
  | none =>
    cases projection with
    | some _ => cases proj
    | none =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp at_
      exact ⟨b, hb, rfl⟩
  | some g =>
    cases projection with
    | none => cases proj
    | some c =>
      cases g with
      | owned _ => cases q <;> cases at_
      | ref _ _ => cases q <;> cases at_
      | range b es ks =>
        cases q with
        | nil => cases at_
        | cons i r =>
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp at_
          exact ⟨b, es, ks, i, e, r, rfl, he, rfl, rfl⟩

/-- Where a version has a number, it has it at the path that leads to its place. -/
theorem number_leads {k : Path} (apart : StateProof.SavedInput.Apart src.projection parent)
    (hit : src.number σ base parent capture t rt version path pre = some word)
    (own : pre = [] → ∀ g, parent = some g → path = [] ∧ g.holds word.map = true)
    (leads : src.versionPath base parent word.place = some k) : version.bind (·.at? k) = some word.value := by
  obtain ⟨proj, q, x, place, at_, valid⟩ := number_table hit own
  have lands := (part_lands proj place).append [Layout.lengths, word.count]
  obtain rfl : k = q ++ [Layout.lengths, word.count] :=
    Option.some.inj (leads.symm.trans (StateProof.SavedInput.path_of_lands apart lands))
  obtain ⟨v, rfl, at_⟩ := Option.bind_eq_some_iff.mp at_
  have table := Kernel.WaysKept.MapPaths.inMap_iff.mp valid
  change v.at? q = some x at at_
  change v.at? (q ++ [Layout.lengths, word.count]) = _
  rw [rel_at?_append, at_, Option.bind_some]
  change x.at? ([Layout.lengths] ++ [word.count]) = _
  rw [rel_at?_append, table]
  rfl

theorem number_site {u : σ.Ty}
    (hit : src.number σ base parent capture t (some u) version path pre = some word) :
    (pre = [] ∧ src.numberAtMap σ base parent capture (t.bind σ.referent) (some u) version path = some word) ∨
      ∃ q el more, StepsTo σ parent.isSome u (pre ++ more) q el ∧ partPlace base parent q = some word.map := by
  unfold RangeSource.number RangeSource.numberUnder at hit
  rcases orElse_cases hit with exact_ | below
  · unfold RangeSource.numberFor at exact_
    split at exact_
    · next empty => exact .inl ⟨List.isEmpty_iff.mp empty, exact_⟩
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp exact_
    obtain ⟨_, eq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨q, el⟩, mem, ok⟩ := List.exists_of_findSome?_eq_some h
    exact .inr ⟨q, el, [], by rw [List.append_nil]; exact wildParts_steps _ _ _ _ _ mem, number_base ok⟩
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp below
    obtain ⟨_, eq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨q, _, el⟩, mem, ok⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨more, steps⟩ := valuesBelow_steps mem
    exact .inr ⟨q, el, more, steps, number_base ok⟩

theorem projected_lookup (laws : StateLaws σ) {m : Place} {es ks xs zs : List Place} {u : σ.Ty}
    (slots : ∀ y ∈ xs, ∃ k, y = m.below [Layout.slots, k])
    (hit : src.number σ (some m) (some (.range ⟨m, none⟩ xs zs)) (some (.range ⟨m, none⟩ es ks)) t
      (some u) version [.field "len"] [] = some ⟨m, es.length, ks⟩) :
    (some u = t.bind σ.referent) ∧ xs = es ∧ zs = ks := by
  rcases number_site hit with ⟨_, h⟩ | ⟨q, _, _, _, addr⟩
  · unfold RangeSource.numberAtMap at h
    obtain ⟨_, eq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    obtain ⟨el, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, eq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, guard_, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨type, same⟩ := Bool.and_eq_true_iff.mp (of_guard_some guard_)
    obtain ⟨_, rfl, rfl⟩ := Held.range.inj (eq_of_beq same)
    exact ⟨by rw [ht, laws.same_ty _ _ type], rfl, rfl⟩
  · cases q with
    | nil => cases addr
    | cons i q =>
      obtain ⟨y, at_, eq⟩ := Option.map_eq_some_iff.mp addr
      obtain ⟨k, rfl⟩ := slots y (List.mem_of_getElem? at_)
      have len := congrArg (fun p : Place => p.path.length) eq
      simp [Place.below] at len

open StateProof.SavedPaths

theorem after_depth {i : String → Option Int} {el endTy u : σ.Ty} {d q : Path}
    (read : afterPath σ i u path d = some (el, []))
    (steps : StepsTo σ false u (path ++ pre) q endTy) : d.length ≤ q.length := by
  induction path generalizing d q u with
  | nil =>
    cases read
    exact Nat.zero_le _
  | cons first rest ih =>
    cases first <;> rw [List.cons_append] at steps <;> cases steps
    · next hf tail =>
      cases d <;> simp only [afterPath, hf] at read
      · cases read
      split at read
      case isFalse => cases read
      exact Nat.succ_le_succ (ih read tail)
    · next hf tail =>
      cases d <;> simp only [afterPath, hf] at read
      · cases read
      split at read
      case isFalse => cases read
      exact Nat.succ_le_succ (ih read tail)
    · next k wild tail =>
      obtain ⟨t, he⟩ : ∃ t, σ.element u = some t := by
        cases he : σ.element u with
        | none => simp [afterPath, he] at read
        | some t => exact ⟨t, rfl⟩
      rw [StateSetting.wild_of_element he] at wild
      cases wild
      cases hk : slotUnder σ u d <;> simp only [afterPath, he, hk] at read
      · cases read
      split at read
      case isFalse => cases read
      have bound := ih read tail
      simp only [List.length_drop, List.length_append, List.length_cons, Bool.false_eq_true, ↓reduceIte] at bound ⊢
      omega

theorem below_not_number (laws : StateLaws σ) {i : String → Option Int} {s : Store} {base : Place}
    {u endTy : σ.Ty} {q : Path} (read : placeBelow σ s i base u path = some word.place)
    (steps : StepsTo σ false u (path ++ pre) q endTy) (addr : base.below q = word.map) : False := by
  obtain ⟨d, el, eq, after⟩ := below_after laws read
  have len := congrArg (fun x : Place => x.path.length) eq
  have depth := after_depth (after []) steps
  simp only [EntriesWord.place, ← addr, Place.below, List.length_append, List.length_cons, List.length_nil] at len depth
  omega

/-- The number cannot be found under an ordinary path to that very
word. The search would have to reach its map in at least as many steps. -/
theorem plain_not_number (laws : StateLaws σ) {st : State σ} {v : SValuation} {r : String} {p : Place}
    {u : σ.Ty} {g : Held} {s : Store} {i : String → Option Int}
    (stand : Stand σ st v r p u g) (read : selectedPlace σ s i u g pre = some word.place)
    (hit : src.number σ (some p) ((st.projectionOf r).bind (contentIn (evalAll σ v st))) capture t
      (some u) version path pre = some word) : False := by
  rcases number_site hit with ⟨rfl, own⟩ | ⟨q, el, more, steps, addr⟩
  · have eq := Option.some.inj (number_base own)
    rcases stand.kind with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩
    · have len := congrArg (fun x : Place => x.path.length) (show p = word.place from Option.some.inj read)
      simp [eq, EntriesWord.place, Place.below] at len
    · cases read
  have parent := stand.from_
  rcases stand.kind with ⟨proj, ks, rfl⟩ | ⟨c, b, es, ks, proj, rfl, apart⟩
  · rw [proj] at steps addr
    rw [SavedPaths.selected_one] at read
    exact below_not_number laws read steps (Option.some.inj addr)
  · rw [proj] at parent steps addr
    rw [Option.bind_some, show contentIn (evalAll σ v st) c = some (.range b es ks) from parent] at steps addr
    cases pre with
    | nil => cases read
    | cons head rest =>
      cases head with
      | field | payload => cases read
      | index x =>
        obtain ⟨_, _, _, _, _, ht, he, first⟩ := selected_element _ _ _ _ _ _ _ _ read
        rw [List.cons_append] at steps
        cases steps with
        | index k same tail =>
          obtain rfl := Option.some.inj ((StateSetting.wild_of_element ht).symm.trans same)
          dsimp only [Option.isSome_some, ↓reduceIte, List.nil_append, partPlace] at addr
          obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp addr
          have over : y.covers word.place = true := by
            unfold EntriesWord.place
            rw [← eq]
            exact covers_iff.mpr ⟨rfl, by simp [Place.below, List.append_assoc]⟩
          have slot := placesApart_index apart he hy (SavedPaths.below_covers first) over
          rw [slot] at he
          obtain rfl := Option.some.inj (he.symm.trans hy)
          exact below_not_number laws first tail eq

end Kernel.DescribeProof.HeldReferences
