import Whitefoot.DescribeProof.LedAlike

/-!
# A part read through a reference (part L8, #2191)

The path written by the act has no root. Its selected plain target supplies
one. Unlike a formation, the read itself requires the version to be readable
along the whole path. Thus the store selection to a present part determines
the version selection too, including where the target lies in a run.
-/

namespace Kernel

namespace LedAlike

open DescribeProof FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- An address in a run's version ends at an aggregate part. The run's own
slots are aggregate parts by the count in the agreement. For a longer path
the element's type gives the same fact at its last step. -/
theorem projected_inside (laws : StateLaws σ) {st : State σ} {memo : List (String × Option Held)}
    {entry S : Store} {root ver : String} {p : Place} {d : FormalReads} {ty : σ.Ty}
    {parent : Held} {V u : Owned} {base : Option Place} {q : Place} {k : Path} {path : SPath}
    (holds : VersionOf st memo entry S root ver p false) (formal : st.formal? root = some d)
    (mode : d.mode.isSome = true) (typed : st.tyOf ver = some ty)
    (based : ReadBase σ ty (some V) true) (value : contentValue memo ver = some V)
    (content : contentIn memo d.capture = some parent) (refers : (st.tyOf d.capture).bind σ.referent = some ty)
    (address : (⟨root, d.capture, some d.capture, []⟩ : RangeSource).address σ (contentIndex memo) base
      (some parent) (some parent) (st.tyOf d.capture) (some V) path = some (q, k))
    (part : V.at? k = some u) : V.partAt k = true := by
  obtain ⟨_, es, _, el, _, captured, _, element, value', _⟩ := versionOf_projected holds formal mode typed
  rw [value] at value'
  cases value'
  rw [captured] at content
  cases content
  obtain ⟨_, rest, z, _, c, r, _, _, _, _, inRun, first, walk, _, atPath, _⟩ :=
    address_slot (src := ⟨root, d.capture, some d.capture, []⟩) rfl (versionOf_apart holds formal captured)
      refers element address part
  rw [atPath]
  have room : z.toNat < V.partCount := by
    unfold VersionOf at holds
    rw [formal] at holds
    obtain ⟨_, _, is_, _, _, counted⟩ := holds
    rw [captured] at is_
    cases is_
    rw [ite_eq_right Bool.false_ne_true] at counted
    obtain ⟨_, value1, count⟩ := counted.2.2.1 _ _ _ rfl
    rw [value] at value1
    cases value1
    rw [count]
    exact (List.getElem?_eq_some_iff.1 inRun).1
  have slot : V.partAt [z.toNat] = true := by
    cases V <;> first | rfl | exact absurd room (Nat.not_lt_zero _)
  by_cases empty : rest = []
  · subst rest
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    rw [← walk.1, List.append_nil]
    exact slot
  · obtain ⟨_, _, same, eq, fits⟩ := based
    rw [element] at same
    cases same
    cases eq
    exact partAt_below first (StateProof.partAt_unmapped slot) (walk_inside laws (fits _ c first) empty walk) (Writes.walk_ne_nil empty walk)

/-- Readability of a nonempty path suffices when the selection in the store
has reached a value. The version needs a type only at this one root. -/
theorem placed_of_version_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} {root ver : String} {p q : Place} {base : σ.Ty} {path : SPath}
    {u : Owned} {parent : Held} (agrees : RootAgreement st (evalAll σ v st) a.entry a.store root ver p)
    (here : v.place root = some p) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some base)
    (based : ReadBase σ base (contentValue (evalAll σ v st) ver) (st.projectionOf root).isSome)
    (isParent : parentIn (evalAll σ v st) (st.projectionOf root) p = some parent)
    (steps : path ≠ []) (known : st.versionRead root path = true)
    (fixed : ∀ y ∈ path.subscripts, st.canon y = y)
    (whole : selectedPlace σ a.store (contentIndex (evalAll σ v st)) base parent path = some q)
    (owned : ownedAt a.store q = some u) : placeAtPath σ st v root path = some q := by
  have holds := versionOf_of_agreement laws agrees
  have canon : ∀ y ∈ path.subscripts, st.canon y = y ∧ st.node? y = st.node? y :=
    fun y inside => ⟨fixed y inside, rfl⟩
  unfold placeAtPath
  rw [here, at_]
  dsimp only
  cases projection : st.projectionOf root with
  | none =>
    rw [projection] at isParent based
    cases Option.some.inj isParent
    obtain ⟨V, k, t, value, same, walk, _⟩ :=
      version_at (t := st) well holds typed projection rfl (.inr known) canon whole owned
    have fits : σ.typed V base = true := based V value
    have inside := walk_inside laws fits steps walk
    dsimp only
    have nonempty : path.isEmpty = false := not_empty (a := []) steps
    rw [nonempty, contentValue_some value, typed]
    dsimp only
    rw [intIn_eq, walk, same]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, inside]
  | some ref =>
    obtain ⟨d, formal, mode, rfl⟩ := projection_formal projection
    rw [projection] at isParent based
    obtain ⟨has_, refers⟩ := formal_base laws well agrees projection typed
    obtain ⟨V, k, value, address, part⟩ := version_slot (t := st) (ref := d.capture) (base := v.place root)
      well holds typed formal mode rfl (.inr known) canon isParent refers whole owned
    rw [value] at based
    have inside := projected_inside laws holds formal mode typed based value isParent refers address part
    have source : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
      unfold State.rangeSource
      rw [projection, canon_of_has well has_]
    have captured : contentIn (evalAll σ v st) d.capture = some parent := isParent
    simp only [source, rangeAddress, at_, Option.bind_some, value, captured, address, Option.any_some, inside,
      ↓reduceIte, Option.map_some]

/-- A plain target of a formed read has a readable path with canonical offsets. -/
theorem plain_readable {st : State σ} (well : st.WellFormed = true) {ref : String} {path : SPath}
    {v : SValuation} {memo : List (String × Option Held)} {t : RefTarget}
    (formed : (st.refReads ref path).isSome = true) (one : st.selectedReadTargets ref v memo = [t])
    (plain : t.capture = .plain) :
    st.versionRead t.root (t.path ++ path.canonical st.canon) = true ∧
      ∀ y ∈ SPath.subscripts (t.path ++ path.canonical st.canon), st.canon y = y := by
  obtain ⟨_, _, _, read⟩ := target_read_at formed one
  unfold State.refReadAt at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
  simp only [plain, beq_self_eq_true, ↓reduceIte] at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨_, checks, _⟩ := Option.bind_eq_some_iff.1 read
  have checks := of_guard_some checks
  simp only [Bool.and_eq_true, List.all_eq_true, Option.any_none, Bool.or_false] at checks
  exact ⟨checks.2, fun y inside => canon_of_has well (StateProof.has_of_isVal (checks.1.2 y inside))⟩

/-- The through case of `PartsAt`. The read goes on to a part of the value
actually found, and the selected target gives the root whose version is typed. -/
theorem plain_of_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {p : Place} {W x : Owned} {ty last : σ.Ty}
    {more : SPath} {r : Path} {name ref : String} {act : Act σ} {t : RefTarget}
    (is_ : q.Is st a v p) (reads : ReadsAt st a v q p W) (held : ownedAt a.store p = some W)
    (part : PartOf σ st v W ty more r x last) (reading : (q.goOn more).reading name = some act)
    (formed : act.formedIn st = true) (root : q.root = none) (through : q.through = some ref)
    (leads : ∀ rty, (st.tyOf (st.canon ref)).bind σ.referent = some rty →
      pathTy σ rty (q.path.canonical st.canon) = some ty)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (captured : ∀ d, st.formal? t.root = some d → a.capture d = contentIn (evalAll σ v st) d.capture)
    (based : ∀ ver base, st.rootVer t.root = some ver → st.tyOf ver = some base →
      ReadBase σ base (contentValue (evalAll σ v st) ver) (st.projectionOf t.root).isSome) :
    PlainAlike σ st v a t (q.path ++ more) := by
  intro plain d formal
  refine ⟨captured d formal, ?_⟩
  obtain ⟨_, h, rty, content, refers, ⟨_, one', resolves⟩, kept, _⟩ := reads.through root ref through
  rw [one] at one'
  cases one'
  obtain ⟨⟨_, one', place⟩, _, _⟩ := is_.2 ref through
  rw [one] at one'
  cases one'
  obtain ⟨c, _, chosen⟩ := readTargets_selected well covers.2.2.1 one (kept t one)
  have readable : (st.refReads ref (q.path ++ more)).isSome = true := by
    simp only [PlaceAt.reading, PlaceAt.goOn, root, through, Option.map_some, Option.some.injEq] at reading
    subst reading
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2
  obtain ⟨known, fixed⟩ := plain_readable (t := { t with cond := c }) well readable chosen plain
  have selected := part.selected held (selected_through content refers place) (leads rty refers)
  rw [← canonical_join] at selected
  obtain ⟨p0, ver, base, parent, here, at_, typed, isParent, whole⟩ :=
    plain_selection laws plain resolves selected (part.owned held)
  obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (t.root, ver) (StateProof.mem_of_lookup _ at_)
  dsimp only at there agrees
  have same : p' = p0 := by
    rw [covers.2.1, there] at here
    exact Option.some.inj here
  subst same
  have steps : t.path ++ SPath.canonical (q.path ++ more) st.canon ≠ [] :=
    fun empty => part.steps (List.append_eq_nil_iff.1 (canonical_nil (List.append_eq_nil_iff.1 empty).2)).2
  have placed := placed_of_version_read (a := a) laws well agrees here at_ typed (based ver base at_ typed)
    isParent steps known fixed whole (part.owned held)
  obtain ⟨h', content', selects⟩ := capture_selects (versionOf_of_agreement laws agrees) formal isParent
  have written : SPath.canonical (t.path ++ (q.path ++ more)) st.canon =
      t.path ++ SPath.canonical (q.path ++ more) st.canon := by
    have inside : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
      rw [one]
      exact List.mem_singleton_self t
    have ok := targetsOf_ok (wellFormed_iff.1 well) _ _ t (List.mem_filter.1 inside).1
    rw [canonical_join, canonical_self t.path fun y listed => canon_of_has well (ok.path y listed)]
  have longer : formalPlace σ st v a t.root (t.path ++ (q.path ++ more)) = some ⟨p.root, p.path ++ r⟩ := by
    unfold formalPlace
    refine Option.bind_eq_some_iff.2 ⟨d, formal, Option.bind_eq_some_iff.2 ⟨base, by
      rw [at_, Option.bind_some]
      exact typed, Option.bind_eq_some_iff.2 ⟨h', (captured d formal).trans content', ?_⟩⟩⟩
    rw [selects, written]
    exact whole
  simp only [leadsAlike, longer, placeUnder, written, placed, beq_self_eq_true, Bool.or_true]

end LedAlike

end Kernel
