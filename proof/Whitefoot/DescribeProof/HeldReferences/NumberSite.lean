module

public import Whitefoot.DescribeProof.HeldReferences.HeaderPaths
public import Whitefoot.DescribeProof.HeldReferences.NumberAlias
public import Whitefoot.DescribeProof.HeldReferences.NumberRuns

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
    · next k he tail =>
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
          obtain rfl := Option.some.inj (ht.symm.trans same)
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
