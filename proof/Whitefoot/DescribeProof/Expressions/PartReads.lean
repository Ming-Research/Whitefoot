module

public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# A read below a place found (part L8, #2181)

A statement that takes a value apart finds the place of the value once and reads each
part below it. `part_read` takes such a read: the path goes on from the place by steps
that lead to a part of the value the store has there (`PartOf`), and the read names that
part. The place of the longer path is found from the shorter one's in the store
(`selected_join`) and in the version the act reads: a root's own version is what the
store has, and one a reference was captured of holds at the address of the shorter path
what the store holds there (`saved_held`), so the address goes on as the store's path
does. Of a parameter's referent the version has the parts the contract names alone, and
that the longer path leads to one place in both is asked (`leadsAlike`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## A walk that goes on -/

theorem canonical_join (f : String → String) (a b : SPath) :
    SPath.canonical (a ++ b) f = SPath.canonical a f ++ SPath.canonical b f := by
  unfold SPath.canonical
  exact List.map_append

/-- A successful read alone can cross a sparse map. The shorter address
and the further part must both exclude such a crossing. -/
theorem partAt_below {V W : Owned} {k r : Path} (held : V.at? k = some W) (clear : V.unmapped k = true)
    (inside : W.partAt r = true) (some_ : r ≠ []) : V.partAt (k ++ r) = true := by
  unfold Owned.partAt at inside ⊢
  rw [List.dropLast_append_of_ne_nil some_, rel_at?_append, held, Option.bind_some]
  obtain ⟨last, rest⟩ := Bool.and_eq_true_iff.1 inside
  refine Bool.and_eq_true_iff.2 ⟨last, ?_⟩
  unfold Owned.unmapped at clear rest ⊢
  refine List.all_eq_true.2 fun i hi => ?_
  have lt := List.mem_range.1 hi
  rw [List.length_append] at lt
  by_cases small : i < k.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt small)]
    exact List.all_eq_true.1 clear i (List.mem_range.2 small)
  · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt small), rel_at?_append, held, Option.bind_some]
    exact List.all_eq_true.1 rest (i - k.length) (List.mem_range.2 (by omega))

/-- What a longer path below an address walks, from what the version holds at the address. -/
theorem walk_from {idx : String → Option Int} {V W : Owned} {e q : Place} {k0 k r : Path} {el t t' : σ.Ty}
    {rest more : SPath} (leads : pathTy σ el rest = some t) (here : V.at? k = some W)
    (walk : walkPath σ idx W t more = some (r, t'))
    (ways : (rest = [] ∧ q = e ∧ k = k0) ∨ ∃ child r0 t0, V.at? k0 = some child ∧
      walkPath σ idx child el rest = some (r0, t0) ∧ q = ⟨e.root, e.path ++ r0⟩ ∧ k = k0 ++ r0) :
    ∃ child tail, V.at? k0 = some child ∧ walkPath σ idx child el (rest ++ more) = some (tail, t') ∧
      (⟨e.root, e.path ++ tail⟩ : Place) = ⟨q.root, q.path ++ r⟩ ∧ k0 ++ tail = k ++ r := by
  rcases ways with ⟨none_, place, address⟩ | ⟨child, r0, t0, part, first, place, address⟩
  · subst none_ place address
    have leads : some el = some t := leads
    cases leads
    exact ⟨W, r, here, walk, rfl, rfl⟩
  · subst place address
    have inner := here
    rw [rel_at?_append, part, Option.bind_some] at inner
    have same := Writes.walk_type first
    rw [leads] at same
    cases same
    exact ⟨child, r0 ++ r, part, walk_join first inner walk, by simp only [List.append_assoc],
      (List.append_assoc _ _ _).symm⟩

theorem not_empty {a b : SPath} (steps : b ≠ []) : (a ++ b).isEmpty = false := by
  cases a with
  | nil =>
    cases b with
    | nil => exact absurd rfl steps
    | cons _ _ => rfl
  | cons _ _ => rfl

theorem placeAddress_join {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {p : Place} {ty : Option σ.Ty} {V W : Owned} {path more : SPath} {q : Place} {k r : Path} {t t' : σ.Ty}
    (first : src.placeAddress σ idx base parent p ty (some V) path = some (q, k)) (here : V.at? k = some W)
    (leads : ((ty.bind σ.referent).bind fun u => pathTy σ u path) = some t)
    (walk : walkPath σ idx W t more = some (r, t')) (steps : more ≠ []) :
    src.placeAddress σ idx base parent p ty (some V) (path ++ more) = some (⟨q.root, q.path ++ r⟩, k ++ r) := by
  unfold RangeSource.placeAddress at first ⊢
  obtain ⟨k0, at_, first⟩ := Option.bind_eq_some_iff.1 first
  obtain ⟨el, refers, first⟩ := Option.bind_eq_some_iff.1 first
  obtain ⟨w, is_, first⟩ := Option.bind_eq_some_iff.1 first
  cases is_
  rw [refers, Option.bind_some] at leads
  obtain ⟨child, tail, part, both, ends, below⟩ := walk_from (e := p) (k0 := k0) leads here walk (by
    split at first
    · next none_ =>
      obtain ⟨_, _, first⟩ := Option.bind_eq_some_iff.1 first
      have same := Prod.mk.inj (Option.some.inj first)
      exact .inl ⟨List.isEmpty_iff.1 none_, same.1.symm, same.2.symm⟩
    · obtain ⟨child, part, first⟩ := Option.bind_eq_some_iff.1 first
      obtain ⟨⟨r0, t0⟩, walked, first⟩ := Option.bind_eq_some_iff.1 first
      have same := Prod.mk.inj (Option.some.inj first)
      exact .inr ⟨child, r0, t0, part, walked, same.1.symm, same.2.symm⟩)
  refine Option.bind_eq_some_iff.2 ⟨k0, at_, Option.bind_eq_some_iff.2 ⟨el, refers, Option.bind_eq_some_iff.2 ⟨V, rfl, ?_⟩⟩⟩
  rw [ite_eq_right (by rw [not_empty steps]; exact Bool.false_ne_true)]
  refine Option.bind_eq_some_iff.2 ⟨child, part, Option.bind_eq_some_iff.2 ⟨(tail, t'), both, ?_⟩⟩
  exact congrArg some (Prod.ext ends below)

theorem elementAddress_join {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent capture : Option Held} {ty : Option σ.Ty} {V W : Owned} {path more : SPath} {q : Place} {k r : Path}
    {t t' : σ.Ty} (first : src.elementAddress σ idx base parent capture ty (some V) path = some (q, k))
    (here : V.at? k = some W) (leads : ((ty.bind σ.referent).bind fun u => pathTy σ u path) = some t)
    (walk : walkPath σ idx W t more = some (r, t')) (steps : more ≠ []) :
    src.elementAddress σ idx base parent capture ty (some V) (path ++ more) =
      some (⟨q.root, q.path ++ r⟩, k ++ r) := by
  cases path with
  | nil => simp [RangeSource.elementAddress] at first
  | cons s rest =>
    cases s with
    | field _ => simp [RangeSource.elementAddress] at first
    | payload _ _ => simp [RangeSource.elementAddress] at first
    | index x =>
      rw [List.cons_append]
      unfold RangeSource.elementAddress at first ⊢
      dsimp only at first ⊢
      obtain ⟨z, index, first⟩ := Option.bind_eq_some_iff.1 first
      obtain ⟨g, low, first⟩ := Option.bind_eq_some_iff.1 first
      obtain ⟨h, is_, first⟩ := Option.bind_eq_some_iff.1 first
      refine Option.bind_eq_some_iff.2 ⟨z, index, Option.bind_eq_some_iff.2 ⟨g, low, Option.bind_eq_some_iff.2 ⟨h, is_, ?_⟩⟩⟩
      split at first
      · next p step =>
        obtain ⟨k0, at_, first⟩ := Option.bind_eq_some_iff.1 first
        obtain ⟨el, element, first⟩ := Option.bind_eq_some_iff.1 first
        obtain ⟨w, same, first⟩ := Option.bind_eq_some_iff.1 first
        cases same
        obtain ⟨u, refers, leads⟩ := Option.bind_eq_some_iff.1 leads
        have element' := element
        rw [refers, Option.bind_some] at element'
        have leads : ((σ.element u).bind fun t => pathTy σ t rest) = some t := leads
        rw [element', Option.bind_some] at leads
        obtain ⟨child, tail, part, both, ends, below⟩ := walk_from (e := p) (k0 := k0) leads here walk (by
          split at first
          · next none_ =>
            obtain ⟨_, _, first⟩ := Option.bind_eq_some_iff.1 first
            have same := Prod.mk.inj (Option.some.inj first)
            exact .inl ⟨List.isEmpty_iff.1 none_, same.1.symm, same.2.symm⟩
          · obtain ⟨child, part, first⟩ := Option.bind_eq_some_iff.1 first
            obtain ⟨⟨r0, t0⟩, walked, first⟩ := Option.bind_eq_some_iff.1 first
            have same := Prod.mk.inj (Option.some.inj first)
            exact .inr ⟨child, r0, t0, part, walked, same.1.symm, same.2.symm⟩)
        refine Option.bind_eq_some_iff.2 ⟨k0, at_, Option.bind_eq_some_iff.2
          ⟨el, element, Option.bind_eq_some_iff.2 ⟨V, rfl, ?_⟩⟩⟩
        rw [ite_eq_right (by rw [not_empty steps]; exact Bool.false_ne_true)]
        refine Option.bind_eq_some_iff.2 ⟨child, part, Option.bind_eq_some_iff.2 ⟨(tail, t'), both, ?_⟩⟩
        exact congrArg some (Prod.ext ends below)
      · cases first

/-- An address goes on below its place as a walk of what the version holds there does. -/
theorem address_join {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent capture : Option Held} {ty : Option σ.Ty} {V W : Owned} {path more : SPath} {q : Place} {k r : Path}
    {t t' : σ.Ty} (first : src.address σ idx base parent capture ty (some V) path = some (q, k))
    (here : V.at? k = some W) (leads : ((ty.bind σ.referent).bind fun u => pathTy σ u path) = some t)
    (walk : walkPath σ idx W t more = some (r, t')) (steps : more ≠ []) :
    src.address σ idx base parent capture ty (some V) (path ++ more) = some (⟨q.root, q.path ++ r⟩, k ++ r) := by
  cases capture with
  | none => exact elementAddress_join first here leads walk steps
  | some h =>
    cases h with
    | ref _ _ => exact placeAddress_join first here leads walk steps
    | owned _ => exact elementAddress_join first here leads walk steps
    | range _ _ _ => exact elementAddress_join first here leads walk steps

/-! ## The place of a longer path below a root -/

/-- The steps `more` lead from the value `W`, of the type `ty`, to its part `x` at `r`, a
part of an aggregate, of the type `last`. -/
structure PartOf (σ : StateSetting) (st : State σ) (v : SValuation) (W : Owned) (ty : σ.Ty) (more : SPath) (r : Path)
    (x : Owned) (last : σ.Ty) : Prop where
  steps : more ≠ []
  walk : walkPath σ (contentIndex (evalAll σ v st)) W ty (more.canonical st.canon) = some (r, last)
  value : W.at? r = some x
  inside : W.partAt r = true
  fits : σ.typed x last = true

theorem PartOf.canonical {st : State σ} {v : SValuation} {W x : Owned} {ty last : σ.Ty} {more : SPath} {r : Path}
    (part : PartOf σ st v W ty more r x last) : more.canonical st.canon ≠ [] :=
  fun none_ => part.steps (canonical_nil none_)

theorem PartOf.owned {st : State σ} {v : SValuation} {W x : Owned} {ty last : σ.Ty} {more : SPath} {r : Path}
    (part : PartOf σ st v W ty more r x last) {S : Store} {p : Place} (held : ownedAt S p = some W) :
    ownedAt S ⟨p.root, p.path ++ r⟩ = some x := by
  rw [ownedAt_suffix, held, Option.bind_some]
  exact part.value

/-- A path that selects the place of a value, with the steps to a part of it, selects the part. -/
theorem PartOf.selected {st : State σ} {v : SValuation} {W x : Owned} {ty last base : σ.Ty} {more path : SPath}
    {r : Path} (part : PartOf σ st v W ty more r x last) {S : Store} {p : Place} (held : ownedAt S p = some W) {h : Held}
    (first : selectedPlace σ S (contentIndex (evalAll σ v st)) base h path = some p) (leads : pathTy σ base path = some ty) :
    selectedPlace σ S (contentIndex (evalAll σ v st)) base h (path ++ more.canonical st.canon) =
      some ⟨p.root, p.path ++ r⟩ :=
  selected_join first leads (selected_of_walk (ks := []) held part.walk) (part.owned held)

/-- One step leads to a part of a value of its type that is an aggregate, as each value with
fields or variants is. -/
theorem part_one (laws : StateLaws σ) {st : State σ} {v : SValuation} {W : Owned} {ty last : σ.Ty} {step : SStep}
    {o : ObservationStep} {i : Nat} (typed : σ.typed W ty = true) (aggregate : ∃ h t ps, W = .agg h t ps)
    (written : SPath.canonical [step] st.canon = [step])
    (at_ : Writes.stepAt (contentIndex (evalAll σ v st)) step = some o)
    (leads : ObservationStep.part σ W ty o = some ([i], last)) :
    ∃ x, W.at? [i] = some x ∧ PartOf σ st v W ty [step] [i] x last := by
  obtain ⟨x, value⟩ := Option.isSome_iff_exists.1 (laws.part_present ty last W o [i] typed leads)
  have walk : walkPath σ (contentIndex (evalAll σ v st)) W ty [step] = some ([i], last) := by
    rw [DescribeProof.ReferencesSelect.walk_cons, at_, Option.bind_some, leads, Option.bind_some]
    dsimp only
    rw [value]
    rfl
  obtain ⟨_, _, _, rfl⟩ := aggregate
  exact ⟨x, value, ⟨List.cons_ne_nil _ _, by rw [written]; exact walk, value, rfl, laws.parts _ _ _ _ _ _ _ typed walk value⟩⟩

theorem unprojected {st : State σ} {root : String} (own : st.formal? root = none) : st.projectionOf root = none := by
  unfold State.projectionOf
  rw [own]
  rfl

/-- The version of a root that is no parameter's referent is what the store holds at the
root's place. -/
theorem own_version {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver : String} {p0 : Place} (own : st.formal? root = none) (at_ : st.rootVer root = some ver)
    (here : v.place root = some p0) : a.store.get? p0 = contentIn (evalAll σ v st) ver := by
  obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
  dsimp only at there agrees
  rw [covers.2.1, there] at here
  cases here
  unfold RootAgreement at agrees
  rw [own] at agrees
  exact agrees.1

/-- A path of a root that is no parameter's referent selects from the root's place what it
names. -/
theorem placed_selected {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver : String} {base : σ.Ty} {path : SPath} {p : Place} (own : st.formal? root = none)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some base)
    (is_ : placeAtPath σ st v root path = some p) : ∃ p0, v.place root = some p0 ∧
      selectedPlace σ a.store (contentIndex (evalAll σ v st)) base (.ref p0) path = some p := by
  unfold placeAtPath at is_
  cases here : v.place root with
  | none =>
    rw [here] at is_
    cases is_
  | some p0 =>
    rw [here, at_] at is_
    dsimp only at is_
    rw [unprojected own] at is_
    dsimp only at is_
    refine ⟨p0, rfl, ?_⟩
    split at is_
    · next none_ =>
      cases is_
      rw [List.isEmpty_iff.1 none_]
      rfl
    · split at is_
      · next w ty0 content type =>
        rw [typed] at type
        cases type
        obtain ⟨⟨k, t⟩, walk, is_⟩ := Option.bind_eq_some_iff.1 is_
        dsimp only at is_
        split at is_
        · cases is_
          refine selected_of_walk (t := t) (W := w) ?_ (by rw [← intIn_eq]; exact walk)
          unfold ownedAt
          rw [own_version covers own at_ here, content]
        · cases is_
      · cases is_

/-- At an unprojected root, the shorter path already checked every
ancestor up to the value whose part is being read. -/
private theorem placed_prefix {st : State σ} {v : SValuation} {root ver : String} {path : SPath}
    {p p0 : Place} {V : Owned} {base : σ.Ty}
    (own : st.formal? root = none) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some base)
    (here : v.place root = some p0) (content : contentIn (evalAll σ v st) ver = some (.owned V))
    (first : placeAtPath σ st v root path = some p) :
    ∃ k, p = ⟨p0.root, p0.path ++ k⟩ ∧ V.unmapped k = true := by
  unfold placeAtPath at first
  rw [here, at_] at first
  dsimp only at first
  rw [unprojected own] at first
  dsimp only at first
  split at first
  · cases first
    exact ⟨[], by simp, rfl⟩
  · rw [content, typed] at first
    dsimp only at first
    obtain ⟨⟨k, _⟩, _, first⟩ := Option.bind_eq_some_iff.1 first
    dsimp only at first
    split at first
    · next part => exact ⟨k, (Option.some.inj first).symm, partAt_unmapped part⟩
    · cases first

/-- And the other way, where the path ends at a part of an aggregate. -/
theorem selected_placed {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver : String} {base : σ.Ty} {path : SPath} {p p0 : Place} {W x : Owned} {r : Path}
    (own : st.formal? root = none) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some base)
    (here : v.place root = some p0) {short : SPath} (first : placeAtPath σ st v root short = some p)
    (steps : path ≠ []) {ks : List Place}
    (selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) base (.ref p0 ks) path = some ⟨p.root, p.path ++ r⟩)
    (held : ownedAt a.store p = some W) (value : W.at? r = some x) (inside : W.partAt r = true) (some_ : r ≠ []) :
    placeAtPath σ st v root path = some ⟨p.root, p.path ++ r⟩ := by
  have owned : ownedAt a.store ⟨p.root, p.path ++ r⟩ = some x := by
    rw [ownedAt_suffix, held, Option.bind_some]
    exact value
  obtain ⟨V, k, t, above, same, walk, _⟩ := selected_ref selected owned
  have content := (own_version covers own at_ here).symm.trans (ownedAt_get above)
  obtain ⟨q, prefix_, clear⟩ := placed_prefix own at_ typed here content first
  have inner : V.at? q = some W := by
    rw [prefix_, ownedAt_suffix, above, Option.bind_some] at held
    exact held
  have pathEq : p.path ++ r = p0.path ++ k := (Place.mk.inj same).2
  simp only [prefix_, List.append_assoc] at pathEq
  have part : V.partAt k = true := by
    rw [← List.append_cancel_left pathEq]
    exact partAt_below inner clear inside some_
  have some' : path.isEmpty = false := not_empty (a := []) steps
  unfold placeAtPath
  rw [here, at_]
  dsimp only
  rw [unprojected own]
  dsimp only
  rw [some', content, typed]
  dsimp only
  rw [intIn_eq, walk, same]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, part]

/-- The place a parameter's capture leads to along a path is the one its version's path
names, where the two are alike. -/
theorem formal_placed {st : State σ} {a : ArrivalAt σ} {v : SValuation} {root : String} {path : SPath} {q : Place}
    {d : FormalReads} (formal : st.formal? root = some d) (alike : leadsAlike σ st v a root path = true)
    (leads : formalPlace σ st v a root path = some q) : placeUnder σ st v root path = some q := by
  unfold leadsAlike at alike
  rw [formal, leads] at alike
  exact eq_of_beq (show (placeUnder σ st v root path == some q) = true by
    simpa only [Option.isNone_some, Bool.false_or] using alike)

/-- What a parameter captured leads along the longer path to the part. -/
theorem formal_part {st : State σ} {a : ArrivalAt σ} {v : SValuation} {root : String} {path more : SPath} {p : Place}
    {W x : Owned} {ty last : σ.Ty} {r : Path} (leads : formalPlace σ st v a root path = some p)
    (held : ownedAt a.store p = some W) (type : st.versionType root path = some ty)
    (part : PartOf σ st v W ty more r x last) :
    formalPlace σ st v a root (path ++ more) = some ⟨p.root, p.path ++ r⟩ := by
  obtain ⟨ver, base, at_, typed, leadsTy⟩ := versionType_spec type
  unfold formalPlace at leads ⊢
  obtain ⟨d, same, leads⟩ := Option.bind_eq_some_iff.1 leads
  obtain ⟨ty0, type0, leads⟩ := Option.bind_eq_some_iff.1 leads
  obtain ⟨h, captured, leads⟩ := Option.bind_eq_some_iff.1 leads
  have same0 := type0
  rw [at_, Option.bind_some, typed] at same0
  cases same0
  refine Option.bind_eq_some_iff.2 ⟨d, same, Option.bind_eq_some_iff.2 ⟨base, type0, Option.bind_eq_some_iff.2
    ⟨h, captured, ?_⟩⟩⟩
  rw [canonical_join]
  exact part.selected held leads (by rw [pathTy_canonical]; exact leadsTy)

/-- The part a path goes on to from a root's place found is at the place the longer path
names, and, below a parameter's referent, at the one its capture leads to. -/
theorem root_part {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {root : String}
    {path more : SPath} {p : Place} {W x : Owned} {ty last : σ.Ty} {r : Path}
    (is_ : placeUnder σ st v root path = some p) (held : ownedAt a.store p = some W)
    (type : st.versionType root path = some ty) (part : PartOf σ st v W ty more r x last)
    (below : ∀ d, st.formal? root = some d → formalPlace σ st v a root path = some p ∧
      leadsAlike σ st v a root (path ++ more) = true) :
    placeUnder σ st v root (path ++ more) = some ⟨p.root, p.path ++ r⟩ ∧
      ∀ d, st.formal? root = some d → formalPlace σ st v a root (path ++ more) = some ⟨p.root, p.path ++ r⟩ := by
  obtain ⟨ver, base, at_, typed, leadsTy⟩ := versionType_spec type
  have leadsTy' : pathTy σ base (path.canonical st.canon) = some ty := by
    rw [pathTy_canonical]
    exact leadsTy
  cases formal : st.formal? root with
  | none =>
    refine ⟨?_, fun d some_ => by cases some_⟩
    obtain ⟨p0, here, first⟩ := placed_selected covers formal at_ typed is_
    unfold placeUnder
    rw [canonical_join]
    exact selected_placed covers formal at_ typed here is_ (fun none_ => part.canonical (List.append_eq_nil_iff.1 none_).2)
      (part.selected held first leadsTy') held part.value part.inside (Writes.walk_ne_nil part.canonical part.walk)
  | some d =>
    obtain ⟨leads, alike⟩ := below d formal
    have longer := formal_part leads held type part
    exact ⟨formal_placed formal alike longer, fun _ _ => longer⟩

/-! ## The place of a longer path through a reference -/

/-- A path selects from a reference's place whatever keys the reference has. -/
theorem selected_keys {S : Store} {idx : String → Option Int} {ty : σ.Ty} {p : Place} {ks ks' : List Place} :
    ∀ path : SPath, selectedPlace σ S idx ty (.ref p ks) path = selectedPlace σ S idx ty (.ref p ks') path
  | [] => rfl
  | _ :: _ => rfl

/-- What a parameter captured selects what the place its referent's targets start from does. -/
theorem capture_selects {st : State σ} {memo : List (String × Option Held)} {entry S : Store} {root ver : String}
    {p0 : Place} {d : FormalReads} {parent : Held} (holds : VersionOf st memo entry S root ver p0 false)
    (formal : st.formal? root = some d) (isParent : parentIn memo (st.projectionOf root) p0 = some parent) :
    ∃ h, contentIn memo d.capture = some h ∧ ∀ (S' : Store) (idx : String → Option Int) (ty : σ.Ty) (path : SPath),
      selectedPlace σ S' idx ty h path = selectedPlace σ S' idx ty parent path := by
  have projection := projection_of_formal formal
  unfold VersionOf at holds
  rw [formal] at holds
  obtain ⟨h, ty, content, _, captureOf, _⟩ := holds
  refine ⟨h, content, fun S' idx ty path => ?_⟩
  cases mode : d.mode with
  | some m =>
    rw [mode] at projection
    have projection : st.projectionOf root = some d.capture := projection
    rw [projection] at isParent
    have isParent : contentIn memo d.capture = some parent := isParent
    rw [content] at isParent
    cases isParent
    rfl
  | none =>
    rw [mode] at projection
    have projection : st.projectionOf root = none := projection
    rw [projection] at isParent
    cases Option.some.inj isParent
    unfold captureTyped at captureOf
    rw [mode] at captureOf
    cases h with
    | ref q sel =>
      simp only [Bool.and_eq_true, beq_iff_eq] at captureOf
      rw [captureOf.1.2]
      exact selected_keys path
    | range _ _ _ => simp at captureOf
    | owned _ => cases captureOf

/-- The type an address through a reference starts from, along the path below its source, is
the reference's referent. -/
theorem source_type (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {v : SValuation} {S : Store}
    {ref : String} {t : RefTarget} {h : Held} {rty : σ.Ty} (operands : ∀ y ∈ t.operands, st.has y = true)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (resolves : targetAt σ st v S t h rty = true)
    (other : t.capture ≠ .plain) (ordinary : t.entriesLength = false) :
    (((st.tyOf (st.canon (t.capture.source ref))).bind σ.referent).bind fun u => pathTy σ u t.capture.below) =
      some rty := by
  obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  cases capture : t.capture with
  | element par below =>
    cases h with
    | owned _ => exact source.elim
    | range _ _ _ =>
      have run := source.1
      rw [capture] at run
      simp [Capture.isRun, Capture.mode?] at run
    | ref q ks =>
      rcases source with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨number, _⟩ | ⟨par', below', _, ty', same, _, _, refers', ⟨ty'', leads, sameTy⟩, _⟩
      · exact absurd plain other
      · rw [capture] at saved
        simp [Capture.isSaved] at saved
      · rw [ordinary] at number; cases number
      · rw [capture] at same
        cases same
        have eq := laws.same_ty _ _ sameTy
        subst eq
        have has_ : st.has par = true := operands par (by
          unfold RefTarget.operands Capture.operands
          rw [capture]
          simp [Capture.parent?])
        show (((st.tyOf (st.canon par)).bind σ.referent).bind fun u => pathTy σ u below) = some rty
        rw [canon_of_has well has_, refers']
        exact leads
  | plain => exact absurd capture other
  | formal _ | interval _ _ _ _ | page _ | segment _ | all | saved _ | entries _ _ =>
    show (((st.tyOf (st.canon ref)).bind σ.referent).bind fun u => pathTy σ u []) = some rty
    rw [refers]
    rfl

/-- What a longer path through a reference takes of the state where the target is a plain
place below a parameter's referent: that the contract's place and the version's are one. -/
def PlainAlike (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (t : RefTarget) (path : SPath) :
    Prop :=
  t.capture = .plain → ∀ d, st.formal? t.root = some d →
    a.capture d = contentIn (evalAll σ v st) d.capture ∧ leadsAlike σ st v a t.root (t.path ++ path) = true

/-- Extend a selected entry below its slot. The table itself is not
an ordinary aggregate, so restart the ordinary check at the entry. -/
private theorem entryPart_join {src : RangeSource} {idx : String → Option Int}
    {loc : Option Place} {parent capture : Option Held} {ty : Option σ.Ty}
    {path more : SPath} {V W : Owned} {k r : Path}
    (first : src.entryPart σ idx loc parent capture ty path V k = true)
    (held : V.at? k = some W) (inside : W.partAt r = true) (ne : r ≠ []) (steps : more ≠ []) :
    src.entryPart σ idx loc parent capture ty (path ++ more) V (k ++ r) = true := by
  unfold RangeSource.entryPart at first ⊢
  generalize ty.bind σ.referent = view at first ⊢
  rcases capture with _ | g
  · cases first
  cases g
  case owned => cases first
  case ref => cases first
  rcases path with _ | ⟨step,rest⟩
  · cases first
  cases step
  case field => cases first
  case payload => cases first
  cases view with
  | none => cases first
  | some =>
    rw [List.cons_append]
    dsimp only at first ⊢
    obtain ⟨el,he,check⟩ := (Option.any_eq_true _ _).1 first
    obtain ⟨same,check⟩ := Bool.and_eq_true_iff.1 check
    obtain ⟨z,hz,check⟩ := (Option.any_eq_true _ _).1 check
    obtain ⟨pos,check⟩ := Bool.and_eq_true_iff.1 check
    obtain ⟨p,hp,check⟩ := (Option.any_eq_true _ _).1 check
    obtain ⟨slot,hs,check⟩ := (Option.any_eq_true _ _).1 check
    refine (Option.any_eq_true _ _).2 ⟨el,he,Bool.and_eq_true_iff.2 ⟨same,
      (Option.any_eq_true _ _).2 ⟨z,hz,Bool.and_eq_true_iff.2 ⟨pos,
      (Option.any_eq_true _ _).2 ⟨p,hp,(Option.any_eq_true _ _).2 ⟨slot,hs,?_⟩⟩⟩⟩⟩⟩
    split at check
    · obtain ⟨head,last⟩ := Bool.and_eq_true_iff.1 check
      have eq := eq_of_beq (Bool.and_eq_true_iff.1 head).2
      have le : slot.length ≤ k.length := by
        have len := congrArg List.length eq
        rw [List.length_take] at len
        omega
      have longer : (rest ++ more).isEmpty = false := by
        cases rest with
        | nil => cases more <;> first | rfl | exact (steps rfl).elim
        | cons => rfl
      refine Bool.and_eq_true_iff.2 ⟨?_,?_⟩
      · rw [List.take_append_of_le_length le]
        exact head
      rw [longer,ite_eq_right Bool.false_ne_true,List.drop_append_of_le_length le]
      split at last
      · have sameSlot := eq_of_beq last
        subst slot
        simpa only [List.drop_length,List.nil_append,held,Option.any_some] using inside
      obtain ⟨child,at_,clear⟩ := (Option.any_eq_true _ _).1 last
      have here := rel_at?_append V slot (k.drop slot.length)
      rw [at_,Option.bind_some] at here
      have join : slot ++ k.drop slot.length = k :=
        (congrArg (· ++ k.drop slot.length) eq.symm).trans (List.take_append_drop ..)
      rw [join] at here
      exact (Option.any_eq_true _ _).2 ⟨child,at_,
        partAt_below (here.symm.trans held) (partAt_unmapped clear) inside ne⟩
    · cases check

/-- A plain target and the path followed from it select from the target root's
parent, including when that parent is a captured run. -/
theorem plain_selection (laws : StateLaws σ) {st : State σ} {v : SValuation} {S : Store} {t : RefTarget}
    {h : Held} {rty : σ.Ty} {path : SPath} {q : Place} {u : Owned} (plain : t.capture = .plain)
    (resolves : targetAt σ st v S t h rty = true)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) rty h path = some q) (owned : ownedAt S q = some u) :
    ∃ p0 ver base parent, v.place t.root = some p0 ∧ st.rootVer t.root = some ver ∧ st.tyOf ver = some base ∧
      parentIn (evalAll σ v st) (st.projectionOf t.root) p0 = some parent ∧
      selectedPlace σ S (contentIndex (evalAll σ v st)) base parent (t.path ++ path) = some q := by
  obtain ⟨p0, ver, base, here, at_, _, typed, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  cases h with
  | owned _ => exact source.elim
  | range _ _ _ =>
    have run := source.1
    rw [plain] at run
    simp [Capture.isRun, Capture.mode?] at run
  | ref q0 ks =>
    rcases source with ⟨_, ⟨ty', leads0, sameTy⟩, parent, isParent, first⟩ | ⟨saved, _⟩ | ⟨_, notPlain, _⟩ | ⟨_, _, _, _, element, _⟩
    rotate_left
    · rw [plain] at saved
      simp [Capture.isSaved] at saved
    · exact absurd plain notPlain
    · rw [plain] at element
      cases element
    have eq := laws.same_ty _ _ sameTy
    subst eq
    exact ⟨p0, ver, base, parent, here, at_, typed, isParent, selected_join first leads0 selected owned⟩

/-- The part a path goes on to from the place found through a reference is at the place the
longer path leads to. -/
theorem through_part (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {t : RefTarget} {path more : SPath} {p : Place}
    {W x : Owned} {ty last rty : σ.Ty} {r : Path} {h : Held} (ok : TargetOk st t)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (resolves : targetAt σ st v a.store t h rty = true)
    (place : throughPlace σ st v a.store ref t path = some p) (held : ownedAt a.store p = some W)
    (leads : pathTy σ rty (path.canonical st.canon) = some ty) (part : PartOf σ st v W ty more r x last)
    (known : t.capture ≠ .plain → t.entriesLength = false → st.versionRead t.root t.path = true) (alike : PlainAlike σ st v a t (path ++ more)) :
    throughPlace σ st v a.store ref t (path ++ more) = some ⟨p.root, p.path ++ r⟩ := by
  have operands : ∀ y ∈ t.path.subscripts ++ t.operands, st.has y = true := fun y listed =>
    (List.mem_append.1 listed).elim (ok.path y) (ok.operands y)
  have selected := part.selected held (selected_through content refers place) leads
  have chosen : t.selected v (evalAll σ v st) = true := by
    unfold throughPlace at place
    obtain ⟨_, chosen, _⟩ := Option.bind_eq_some_iff.1 place
    exact of_guard_some chosen
  have version : (if t.capture == .plain then
      placeAtPath σ st v t.root (t.path ++ (path.canonical st.canon ++ more.canonical st.canon))
      else (rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
        (t.capture.below ++ (path.canonical st.canon ++ more.canonical st.canon))).bind fun pair =>
          if slotBacked ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) a.store pair.1 pair.2
          then some pair.1 else none) =
        some ⟨p.root, p.path ++ r⟩ := by
    split
    · next plain =>
      have plain : t.capture = .plain := by simpa using plain
      obtain ⟨p0, ver, base, parent, here, at_, typed, isParent, whole⟩ :=
        plain_selection laws plain resolves selected (part.owned held)
      cases formal : st.formal? t.root with
      | none =>
        rw [unprojected formal] at isParent
        cases Option.some.inj isParent
        have short := (Writes.throughPlace_at place).resolve_right (fun h => by
          have bad := h.1
          simp [plain] at bad)
        exact selected_placed covers formal at_ typed here short.2
          (fun none_ => part.canonical (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 none_).2).2) whole held
          part.value part.inside (Writes.walk_ne_nil part.canonical part.walk)
      | some d =>
        obtain ⟨captured, alike⟩ := alike plain d formal
        obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (t.root, ver) (StateProof.mem_of_lookup _ at_)
        dsimp only at there agrees
        have same : p' = p0 := by
          rw [covers.2.1, there] at here
          exact Option.some.inj here
        subst same
        obtain ⟨h', content', selects⟩ := capture_selects (versionOf_of_agreement laws agrees) formal isParent
        have written : SPath.canonical (t.path ++ (path ++ more)) st.canon =
            t.path ++ (path.canonical st.canon ++ more.canonical st.canon) := by
          rw [canonical_join, canonical_join,
            canonical_self t.path fun y listed => canon_of_has well (ok.path y listed)]
        have longer : formalPlace σ st v a t.root (t.path ++ (path ++ more)) = some ⟨p.root, p.path ++ r⟩ := by
          unfold formalPlace
          refine Option.bind_eq_some_iff.2 ⟨d, formal, Option.bind_eq_some_iff.2 ⟨base, by
            rw [at_, Option.bind_some]
            exact typed, Option.bind_eq_some_iff.2 ⟨h', captured.trans content', ?_⟩⟩⟩
          rw [selects, written]
          exact whole
        have placed := formal_placed formal alike longer
        unfold placeUnder at placed
        rw [written] at placed
        exact placed
    · next other =>
      have other : t.capture ≠ .plain := by simpa using other
      rcases Writes.throughPlace_at place with ⟨plain, _⟩ | ⟨_, inside, k, address⟩
      · exact absurd (by simpa using plain) other
      rw [source_canon well content] at address ⊢
      have short := (rangeAddress_spec address).1
      obtain ⟨V, value, here⟩ := saved_held laws well covers operands content resolves other (heldWithin_ordinary inside) (known other (heldWithin_ordinary inside)) held short
      have source := source_type laws well ok.operands refers resolves other (heldWithin_ordinary inside)
      obtain ⟨u, from_, below⟩ := Option.bind_eq_some_iff.1 source
      have version : (st.rootVer (st.rangeSource t.root (t.capture.source ref)).root).bind
          (contentValue (evalAll σ v st)) = some V := value
      rw [version] at short
      have long := address_join short here (t := ty) (Option.bind_eq_some_iff.2 ⟨u, from_, by
        rw [DescribeProof.RootTypes.pathTy_append, below, Option.bind_some]
        exact leads⟩) part.walk part.canonical
      rw [List.append_assoc] at long
      have prefix_ := (rangeAddress_spec address).2
      rw [version, Option.any_some] at prefix_
      have ne := Writes.walk_ne_nil part.canonical part.walk
      have backed : slotBacked (some V) a.store ⟨p.root,p.path ++ r⟩ (k ++ r) = true := by
        unfold slotBacked
        rw [Option.bind_some,List.dropLast_append_of_ne_nil ne,rel_at?_append,here,Option.bind_some]
        have parent := (Bool.and_eq_true_iff.1 part.inside).1
        split
        · next m bad => rw [bad] at parent; cases parent
        · rfl
      unfold rangeAddress
      dsimp only
      rw [version,long,Option.bind_some,Option.any_some]
      split
      · simp only [Option.bind_some,value,backed,↓reduceIte]
      · rename_i denied
        exfalso
        apply denied
        rcases Bool.or_eq_true_iff.1 prefix_ with plain | entry
        · exact Bool.or_eq_true_iff.2 (.inl (partAt_below here (partAt_unmapped plain) part.inside ne))
        obtain ⟨diff,first⟩ := Bool.and_eq_true_iff.1 entry
        have extended := entryPart_join first here part.inside ne part.canonical
        rw [List.append_assoc] at extended
        exact Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨diff,extended⟩))
  have within : (t.capture == .plain ||
      heldWithin σ st v t (t.capture.source (st.canon ref))) = true := by
    rcases Writes.throughPlace_at place with ⟨plain, _⟩ | ⟨_, inside, _⟩
    · exact Bool.or_eq_true_iff.2 (.inl plain)
    · exact Bool.or_eq_true_iff.2 (.inr inside)
  unfold throughPlace
  dsimp only
  refine Option.bind_eq_some_iff.2 ⟨(), by rw [chosen]; rfl, Option.bind_eq_some_iff.2 ⟨h, content,
    Option.bind_eq_some_iff.2 ⟨rty, refers, Option.bind_eq_some_iff.2 ⟨_, by rw [canonical_join]; exact selected, ?_⟩⟩⟩⟩
  rw [canonical_join]
  rw [within]
  cases plain : (t.capture == .plain) with
  | true =>
    rw [plain, ite_eq_left rfl] at version
    simp only [↓reduceIte]
    exact Option.bind_eq_some_iff.2 ⟨_, version, by simp [guard]⟩
  | false =>
    rw [plain, ite_eq_right Bool.false_ne_true] at version
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Option.bind_eq_some_iff.2 ⟨_, version, by simp [guard]⟩

/-! ## The read -/

/-- The selected target of a formed read has an individual read. -/
theorem target_read_at {st : State σ} {ref : String} {path : SPath} {v : SValuation} {memo : List (String × Option Held)}
    {t : RefTarget} (formed : (st.refReads ref path).isSome = true) (one : st.selectedReadTargets ref v memo = [t]) :
    ∃ ty origin r, st.refReadAt ty ref (path.canonical st.canon) origin t = some r := by
  obtain ⟨⟨ty, selection, reads⟩, all_⟩ := Option.isSome_iff_exists.1 formed
  have parts := (refReads_parts all_).2
  have targets : (reads.filter (RefRead.selected (selection.origin v.took) v memo)).map RefRead.target = [t] := by
    unfold State.selectedReadTargets at one
    unfold State.refReads at all_
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 all_
    obtain ⟨⟨sel, ts⟩, given_, rest⟩ := Option.bind_eq_some_iff.1 rest
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
    obtain ⟨rs, each, rest⟩ := Option.bind_eq_some_iff.1 rest
    cases Option.some.inj rest
    rw [given_] at one
    rw [reads_selected (fun p r h => refReadAt_target h) ts each]
    exact one
  have inside : t ∈ (reads.filter (RefRead.selected (selection.origin v.took) v memo)).map RefRead.target := by
    rw [targets]
    exact List.mem_singleton_self t
  obtain ⟨r, listed, rfl⟩ := List.mem_map.1 inside
  obtain ⟨origin, read⟩ := parts r (List.mem_filter.1 listed).1
  exact ⟨ty, origin, r, read⟩

/-- A read through a reference that the state forms may read, for a target that is not a
plain place or an Entries length, the target's version along the target's path. -/
theorem target_known {st : State σ} {ref : String} {path : SPath} {v : SValuation} {memo : List (String × Option Held)}
    {t : RefTarget} (formed : (st.refReads ref path).isSome = true) (one : st.selectedReadTargets ref v memo = [t])
    (other : t.capture ≠ .plain) (ordinary : t.entriesLength = false) : st.versionRead t.root t.path = true := by
  obtain ⟨_, _, _, read⟩ := target_read_at formed one
  unfold State.refReadAt State.refReadVersion at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
  split at read
  · next plain => exact absurd (by simpa using plain) other
  · obtain ⟨_, checks, _⟩ := Option.bind_eq_some_iff.1 read
    have checks := of_guard_some checks
    simp only [Bool.and_eq_true] at checks
    simpa only [ordinary, Bool.and_false, Bool.or_false] using checks.2

/-- The place `q` with the steps `more` after it. -/
def _root_.Kernel.PlaceAt.goOn (q : PlaceAt) (more : SPath) : PlaceAt := { q with path := q.path ++ more }

/-- What a read below the place takes of the state, beside what a read of the whole place
does (`ReadsAt`): the type the place's path leads to, and that the longer path leads below
a parameter's referent to one place in its version and in the store. -/
structure PartsAt (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : PlaceAt) (more : SPath) (ty : σ.Ty) :
    Prop where
  root : ∀ r, q.root = some r → st.versionType r q.path = some ty ∧
    ∀ d, st.formal? r = some d → leadsAlike σ st v a r (q.path ++ more) = true
  through : q.root = none → ∀ ref, q.through = some ref →
    (∀ rty, (st.tyOf (st.canon ref)).bind σ.referent = some rty → pathTy σ rty (q.path.canonical st.canon) = some ty) ∧
      ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
        PlainAlike σ st v a t (q.path ++ more)

/-- Where a path leads to a type and goes on by the steps to a part, it leads to the part's. -/
theorem PartOf.leads {st : State σ} {v : SValuation} {W x : Owned} {ty last base ty' : σ.Ty} {more path : SPath}
    {r : Path} (part : PartOf σ st v W ty more r x last) (first : pathTy σ base path = some ty)
    (both : pathTy σ base (path ++ more) = some ty') : σ.typed x ty' = true := by
  have walked := Writes.walk_type part.walk
  rw [pathTy_canonical] at walked
  rw [DescribeProof.RootTypes.pathTy_append, first, Option.bind_some, walked] at both
  cases both
  exact part.fits

/-- The read of a part of the value at a place its acts name is taken, and names the part. -/
theorem part_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {q : PlaceAt} {more : SPath} {name : String} {act : Act σ}
    (reading : (q.goOn more).reading name = some act) (formed : act.formedIn st = true) {p : Place} {W x : Owned}
    {r : Path} (got : a.store.get? p = some (.owned W))
    (each : ∀ v, prior v → CoversUnder σ st a v → q.Is st a v p ∧ ReadsAt st a v q p W ∧
      ∃ ty last, PartOf σ st v W ty more r x last ∧ PartsAt st a v q more ty) (value : W.at? r = some x) :
    ∃ last, ActsTaken σ st [act] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned x) := by
  have held : ownedAt a.store p = some W := by
    unfold ownedAt
    rw [got]
  have got' : a.store.get? ⟨p.root, p.path ++ r⟩ = some (.owned x) := ownedAt_get (by
    rw [ownedAt_suffix, held, Option.bind_some]
    exact value)
  cases root : q.root with
  | some r0 =>
    refine place_read laws well runs (q := { q.goOn more with through := none }) (by
      simp only [PlaceAt.reading, PlaceAt.goOn, root] at reading ⊢
      exact reading) formed got' fun v holds covers => ?_
    obtain ⟨is_, reads, ty, last, part, parts⟩ := each v holds covers
    obtain ⟨type, alike⟩ := parts.root r0 root
    obtain ⟨placed, longer⟩ := root_part covers (is_.1 r0 root).1 held type part fun d formal =>
      ⟨(reads.root r0 root d formal).leads, alike d formal⟩
    refine ⟨⟨fun r1 same => ?_, fun _ _ none_ => by cases none_⟩, ⟨fun r1 same d formal => ?_, fun none_ => ?_⟩⟩
    · have same : q.root = some r1 := same
      rw [root] at same
      cases same
      exact placed
    · have same : q.root = some r1 := same
      rw [root] at same
      cases same
      obtain ⟨_, valid, holder, captured, _⟩ := reads.root r0 root d formal
      refine ⟨fun ty' type' => ?_, valid, holder, captured, longer d formal⟩
      have type' : st.versionType r0 (q.path ++ more) = some ty' := type'
      obtain ⟨_, _, at_, typed, first⟩ := versionType_spec type
      obtain ⟨_, _, at', typed', both⟩ := versionType_spec type'
      rw [at_] at at'
      cases at'
      rw [typed] at typed'
      cases typed'
      exact part.leads first both
    · have none_ : q.root = none := none_
      rw [root] at none_
      cases none_
  | none =>
    refine place_read laws well runs reading formed got' fun v holds covers => ?_
    obtain ⟨is_, reads, ty, last, part, parts⟩ := each v holds covers
    refine ⟨⟨fun r1 same => ?_, fun _ ref through => ?_⟩, ⟨fun r1 same => ?_, fun _ ref through => ?_⟩⟩
    · have same : q.root = some r1 := same
      rw [root] at same
      cases same
    · have through : q.through = some ref := through
      obtain ⟨_, h, rty, content, refers, ⟨t, one, resolves⟩, kept, _⟩ := reads.through root ref through
      obtain ⟨⟨t', one', place⟩, _, _⟩ := is_.2 ref through
      rw [one] at one'
      cases one'
      obtain ⟨leads, alike⟩ := parts.through root ref through
      have inside : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [one]
        exact List.mem_singleton_self t
      have ok := targetsOf_ok (wellFormed_iff.1 well) _ _ t (List.mem_filter.1 inside).1
      obtain ⟨c, _, chosen⟩ := readTargets_selected well covers.2.2.1 one (kept t one)
      have readable : (st.refReads ref (q.path ++ more)).isSome = true := by
        simp only [PlaceAt.reading, PlaceAt.goOn, root, through, Option.map_some, Option.some.injEq] at reading
        subst reading
        simp only [Act.formedIn, Bool.and_eq_true] at formed
        exact formed.1.2
      exact ⟨t, one, through_part laws well covers ok content refers resolves place held (leads rty refers) part
        (fun other => target_known (t := { t with cond := c }) readable chosen other) (alike t one)⟩
    · have same : q.root = some r1 := same
      rw [root] at same
      cases same
    · have through : q.through = some ref := through
      obtain ⟨valid, h, rty, content, refers, selected, kept, _⟩ := reads.through root ref through
      refine ⟨valid, h, rty, content, refers, selected, kept, fun ty' both => ?_⟩
      have both : pathTy σ rty (SPath.canonical (q.path ++ more) st.canon) = some ty' := both
      rw [pathTy_canonical] at both
      have first := (parts.through root ref through).1 rty refers
      rw [pathTy_canonical] at first
      exact part.leads first both

section Way

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done mid : List (Act (R.setting src))} {b : ArrivalAt (R.setting src)}

/-- The read of a part of the value at a place a row has found is taken after other acts that
only read, and names the part (`found_read` for the whole value). -/
theorem found_part_read (laws : StateLaws (R.setting src)) (well : st0.WellFormed = true)
    (selects : SelectsReferences R src env start m prior) (along : Along R src m prior s f st0 inputs done b held)
    {q : PlaceAt} {place : Place}
    (is_ : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) b v →
      q.Is (st0.applyAll done) b v place)
    (still : ∀ act ∈ mid, steady act = true) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (st0.applyAll done) mid b b held out) {more : SPath} {name : String}
    {act : Act (R.setting src)} (reading : (q.goOn more).reading name = some act)
    (edge : OnEdge R src f st0 (done ++ mid ++ [act])) (formed : st0.actsFormed (done ++ mid ++ [act]) = true)
    (runs : RunsListed (R.setting src) (st0.applyAll (done ++ mid))) {W x : Owned} {r : Path}
    (got : b.store.get? place = some (.owned W)) (value : W.at? r = some x)
    (there : ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ mid)) b w →
      ReadsThere (st0.applyAll (done ++ mid)) b w q place W ∧ ∃ ty last,
        PartOf (R.setting src) (st0.applyAll (done ++ mid)) w W ty more r x last ∧
          PartsAt (st0.applyAll (done ++ mid)) b w q more ty) :
    ∃ last, ActsTaken (R.setting src) (st0.applyAll (done ++ mid)) [act] b b out last ∧
      ∀ w, last w → contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ mid ++ [act])))
        ((st0.applyAll (done ++ mid ++ [act])).canon name) = some (.owned x) := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨formed, formedAct⟩ := formed
  have one : act.formedIn (st0.applyAll (done ++ mid)) = true := by
    simpa only [State.actsFormed, Bool.and_true] using formedAct
  obtain ⟨last, acts, content⟩ := part_read laws (acts_wellFormed laws well formed) runs (prior := out) reading one got
    (fun w holds covers =>
      let ⟨is_, reads⟩ := found_later laws well selects along is_ still taken edge formed
        (reading_known (q := q.goOn more) reading one) holds covers
      ⟨is_, reads (there w holds covers).1, (there w holds covers).2⟩) value
  refine ⟨last, acts, fun w holds => ?_⟩
  rw [State.applyAll_append st0 (done ++ mid)]
  exact content w holds

end Way

end FormsProof

end Kernel
