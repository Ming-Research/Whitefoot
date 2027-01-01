module

public import Whitefoot.DescribeProof.Expressions.LedPlaces
public import Whitefoot.DescribeProof.Expressions.PlaceSteps

/-!
# Where a path through a reference leads (part L8, #2200)

A reference that resolves in the store (`SelectedSource`) and a path that leads from what
it refers to, to a place of the store that holds a value, name that place by the state's
checked way too (`throughPlace`). Three things have to agree: the reference has one target
selected, what it holds leads to the place, and the target's own path does in the version
the state has of its root.

- `through_plain` is of a target that is a plain place. Where its root is a parameter's
  referent, that the version and the store lead alike is asked (`PlainAlike`).
- `through_own` is of any other target of an ordinary root: a run, an element of one, or
  what a loop's header saved. The version is what the store holds of the root.
- `through_led` is of such a target of any root, and takes the address in the version.

That the locations of the reference name the place (`heldWithin`) is asked in the last
two. Nothing here is of one edge or of the acts before it.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- An indirect access also checks the physical slot of a sparse entry. -/
def backedAddress (store : Store) (σ : StateSetting) (st : State σ) (v : SValuation)
    (src : RangeSource) (path : SPath) : Option Place :=
  (rangeAddress σ st v src path).bind fun pair =>
    if slotBacked ((st.rootVer src.root).bind (contentValue (evalAll σ v st))) store pair.1 pair.2
    then some pair.1 else none

theorem part_backed {V : Owned} {k : Path} (inside : V.partAt k = true) (store : Store) (p : Place) :
    slotBacked (some V) store p k = true := by
  have parent := (Bool.and_eq_true_iff.1 inside).1
  unfold slotBacked
  rw [Option.bind_some]
  split
  · next m bad => rw [bad] at parent; cases parent
  · rfl

/-! ## Parts of aggregates -/

/-- The part a path leads to in a value of a type is a part of an aggregate, never an entry
of a map. -/
theorem walk_ends_inside (laws : StateLaws σ) {idx : String → Option Int} :
    ∀ {path : SPath} {w : Owned} {ty t : σ.Ty} {q : Path}, σ.typed w ty = true → path ≠ [] →
      walkPath σ idx w ty path = some (q, t) → w.partAt q = true
  | [], _, _, _, _, _, steps, _ => absurd rfl steps
  | s :: path, w, ty, t, q, typed, _, walk => by
    obtain ⟨o, p, el, at_, part, rest⟩ := Writes.walk_uncons walk
    have first := laws.part_inside ty el w o p typed part
    rcases rest with ⟨c, r, here, tail, rfl⟩ | ⟨_, rfl, _⟩
    · by_cases empty : path = []
      · subst empty
        simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at tail
        rw [← tail.1, List.append_nil]
        exact first
      · have one : walkPath σ idx w ty [s] = some (p, el) := walk_one at_ part here
        exact partAt_below here (partAt_unmapped first)
          (walk_ends_inside laws (laws.parts idx w ty [s] p el c typed one here) empty tail)
          (Writes.walk_ne_nil empty tail)
    · exact first

/-- A part that holds a value and lies in no map is a part of an aggregate. -/
theorem partAt_held {w u : Owned} {q : Path} (at_ : w.at? q = some u) (some_ : q ≠ []) (clear : w.unmapped q = true) :
    w.partAt q = true := by
  unfold Owned.partAt
  rw [clear, Bool.and_true]
  obtain ⟨front, i, rfl⟩ := snoc_of_ne some_
  rw [List.dropLast_concat]
  rw [rel_at?_append] at at_
  obtain ⟨c, here, last⟩ := Option.bind_eq_some_iff.1 at_
  rw [here]
  cases c with
  | agg => rfl
  | keyed m =>
    unfold Owned.unmapped at clear
    have one : (match w.at? ((front ++ [i]).take front.length) with
        | some (.keyed _) => false
        | _ => true) = true := List.all_eq_true.1 clear front.length (List.mem_range.2 (by simp))
    rw [List.take_left, here] at one
    simp at one
  | _ => simp [Owned.at?] at last

/-! ## An ordinary root -/

/-- What a place of the store below an ordinary root holds, the root's version holds along
what is left of the place. -/
theorem own_held {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {root ver : String}
    {p0 : Place} {k : Path} {u : Owned} (own : st.formal? root = none) (at_ : st.rootVer root = some ver)
    (here : v.place root = some p0) (got : ownedAt a.store ⟨p0.root, p0.path ++ k⟩ = some u) :
    ∃ V, ownedAt a.store p0 = some V ∧ contentIn (evalAll σ v st) ver = some (.owned V) ∧ V.at? k = some u := by
  rw [ownedAt_suffix] at got
  obtain ⟨V, above, part⟩ := Option.bind_eq_some_iff.1 got
  exact ⟨V, above, (own_version covers own at_ here).symm.trans (ownedAt_get above), part⟩

/-- A path that leads from an ordinary root to a value of the store leads there in the
root's version. -/
theorem own_placed (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {root ver : String} {base : σ.Ty} {p0 p : Place} {ks : List Place} {path : SPath}
    {u : Owned} (own : st.formal? root = none) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some base)
    (here : v.place root = some p0)
    (selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) base (.ref p0 ks) path = some p)
    (got : ownedAt a.store p = some u) : placeAtPath σ st v root path = some p := by
  obtain ⟨V, k, t, above, rfl, walk, _⟩ := selected_ref selected got
  have content : contentIn (evalAll σ v st) ver = some (.owned V) :=
    (own_version covers own at_ here).symm.trans (ownedAt_get above)
  unfold placeAtPath
  rw [here, at_]
  dsimp only
  rw [unprojected own]
  dsimp only
  by_cases steps : path = []
  · subst steps
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    rw [← walk.1, List.append_nil]
    rfl
  · have some_ : path.isEmpty = false := not_empty (a := []) steps
    have part : V.partAt k = true :=
      walk_ends_inside laws (own_read_base covers own at_ typed V (contentValue_of content)) steps walk
    rw [some_, content, typed]
    dsimp only
    rw [intIn_eq, walk]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, part]

/-- A path that leads from what a reference value holds to a value of the store leads
there in the version of the ordinary root the held places are below. -/
theorem own_address {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver s : String} {p0 p : Place} {h : Held} {ty : σ.Ty} {path : SPath} {u : Owned}
    (own : st.formal? root = none) (at_ : st.rootVer root = some ver) (here : v.place root = some p0)
    (content : contentIn (evalAll σ v st) (st.canon s) = some h)
    (refers : (st.tyOf (st.canon s)).bind σ.referent = some ty)
    (selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h path = some p)
    (got : ownedAt a.store p = some u) (below : ∀ e ∈ heldPlaces h, ∃ k, e = ⟨p0.root, p0.path ++ k⟩)
    (clear : ∀ V k, ownedAt a.store p0 = some V → p = ⟨p0.root, p0.path ++ k⟩ → V.partAt k = true)
    (strict : ∀ b es ks, h = .range b es ks → p0 ∉ es) :
    backedAddress a.store σ st v (st.rangeSource root s) path = some p := by
  have plain : (st.rangeSource root s).projection = none := unprojected own
  suffices address : ∃ V k, (st.rootVer (st.rangeSource root s).root).bind (contentValue (evalAll σ v st)) = some V ∧
      V.partAt k = true ∧ (st.rangeSource root s).address σ (contentIndex (evalAll σ v st))
        (v.place (st.rangeSource root s).root)
        ((st.rangeSource root s).projection.bind (contentIn (evalAll σ v st)))
        (contentIn (evalAll σ v st) (st.rangeSource root s).ref) (st.tyOf (st.rangeSource root s).ref) (some V) path =
          some (p, k) by
    obtain ⟨V, k, version, part, address⟩ := address
    unfold backedAddress rangeAddress
    dsimp only
    rw [version, address, Option.bind_some]
    simp only [Option.any_some, part, Bool.true_or, ↓reduceIte, Option.bind_some, part_backed part]
  have root_ : (st.rangeSource root s).root = root := rfl
  have ref_ : (st.rangeSource root s).ref = st.canon s := rfl
  rw [root_, ref_, here, content]
  cases h with
  | owned _ => simp [selectedPlace] at selected
  | ref e ks =>
    obtain ⟨k, rfl⟩ := below e List.mem_cons_self
    obtain ⟨W, r, t, held, rfl, walk, value⟩ := selected_ref selected got
    obtain ⟨V, above, version, first⟩ := own_held covers own at_ here held
    have part := clear V (k ++ r) above (by simp only [List.append_assoc])
    refine ⟨V, k ++ r, by rw [at_, Option.bind_some]; exact contentValue_of version, part, ?_⟩
    show (st.rangeSource root s).placeAddress σ _ _ _ _ _ _ _ = _
    have loc := versionPath_plain plain p0 ((st.rangeSource root s).projection.bind (contentIn (evalAll σ v st))) k
    unfold RangeSource.placeAddress
    by_cases steps : path = []
    · subst steps
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
      obtain ⟨rfl, _⟩ := walk
      have room : k = [] ∨ (V.setAt k none).isSome = true :=
        (Decidable.em (k = [])).imp_right fun whole => setAt_of_at whole first
      simp [loc, refers, guard, room]
    · have some_ : path.isEmpty = false := not_empty (a := []) steps
      simp [loc, refers, some_, first, walk]
  | range b es ks =>
    obtain ⟨x, rest, z, el, e, c, r, t, rfl, index, low, element, picked, held, walk, value, rfl⟩ :=
      selected_range selected got
    have listed : e ∈ es := List.mem_of_getElem? picked
    obtain ⟨k, rfl⟩ := below e listed
    obtain ⟨V, above, version, first⟩ := own_held covers own at_ here held
    have part := clear V (k ++ r) above (by simp only [List.append_assoc])
    refine ⟨V, k ++ r, by rw [at_, Option.bind_some]; exact contentValue_of version, part, ?_⟩
    have loc := versionPath_plain plain p0 ((st.rangeSource root s).projection.bind (contentIn (evalAll σ v st))) k
    refine address_of index low picked loc refers element (fun _ whole => ?_) first walk
    subst whole
    rw [List.append_nil] at listed
    exact strict b es ks rfl listed

/-! ## The place through the reference -/

/-- The place of a path through a reference, from the three ways to it. -/
theorem through_ways {st : State σ} {S : Store} {v : SValuation} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} {h : Held} {rty : σ.Ty} (chosen : t.selected v (evalAll σ v st) = true)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) rty h (path.canonical st.canon) = some p)
    (version : (if t.capture == .plain then placeAtPath σ st v t.root (t.path ++ path.canonical st.canon)
      else backedAddress S σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
        (t.capture.below ++ path.canonical st.canon)) = some p)
    (within : (t.capture == .plain || heldWithin σ st v t (t.capture.source (st.canon ref))) = true) :
    throughPlace σ st v S ref t path = some p := by
  unfold throughPlace
  dsimp only
  refine Option.bind_eq_some_iff.2 ⟨(), by rw [chosen]; rfl, Option.bind_eq_some_iff.2 ⟨h, content,
    Option.bind_eq_some_iff.2 ⟨rty, refers, Option.bind_eq_some_iff.2 ⟨p, selected, ?_⟩⟩⟩⟩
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

/-- A path through a reference whose target is a plain place names the place of the store
that the path leads to. -/
theorem through_plain (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} {u : Owned} {h : Held} {rty : σ.Ty} (ok : TargetOk st t) (plain : t.capture = .plain)
    (chosen : t.selected v (evalAll σ v st) = true) (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (resolves : targetAt σ st v a.store t h rty = true)
    (selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) rty h (path.canonical st.canon) = some p)
    (got : ownedAt a.store p = some u) (alike : PlainAlike σ st v a t path) :
    throughPlace σ st v a.store ref t path = some p := by
  have is_ : (t.capture == .plain) = true := by simp [plain]
  refine through_ways chosen content refers selected ?_ (by rw [is_]; rfl)
  rw [ite_eq_left is_]
  obtain ⟨p0, ver, base, here, at_, _, typed, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  cases h with
  | owned _ => exact source.elim
  | range _ _ _ =>
    have run := source.1
    rw [plain] at run
    simp [Capture.isRun, Capture.mode?] at run
  | ref q0 ks =>
    rcases source with ⟨_, ⟨ty', leads0, sameTy⟩, parent, isParent, first⟩ | ⟨saved, _⟩ | ⟨_, other, _⟩ |
      ⟨_, _, _, _, element, _⟩
    rotate_left
    · rw [plain] at saved
      simp [Capture.isSaved] at saved
    · exact absurd plain other
    · rw [plain] at element
      cases element
    have eq := laws.same_ty _ _ sameTy
    subst eq
    have whole := selected_join first leads0 selected got
    cases formal : st.formal? t.root with
    | none =>
      rw [unprojected formal] at isParent
      cases Option.some.inj isParent
      exact own_placed laws covers formal at_ typed here whole got
    | some d =>
      obtain ⟨captured, alike⟩ := alike plain d formal
      obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (t.root, ver) (StateProof.mem_of_lookup _ at_)
      dsimp only at there agrees
      have same : p' = p0 := by
        rw [covers.2.1, there] at here
        exact Option.some.inj here
      subst same
      obtain ⟨h', content', selects⟩ := capture_selects (versionOf_of_agreement laws agrees) formal isParent
      have written : SPath.canonical (t.path ++ path) st.canon = t.path ++ path.canonical st.canon := by
        rw [canonical_join, canonical_self t.path fun y listed => canon_of_has well (ok.path y listed)]
      have led : formalPlace σ st v a t.root (t.path ++ path) = some p := by
        unfold formalPlace
        refine Option.bind_eq_some_iff.2 ⟨d, formal, Option.bind_eq_some_iff.2 ⟨base, by
          rw [at_, Option.bind_some]
          exact typed, Option.bind_eq_some_iff.2 ⟨h', captured.trans content', ?_⟩⟩⟩
        rw [selects, written]
        exact whole
      have placed := formal_placed formal alike led
      unfold placeUnder at placed
      rw [written] at placed
      exact placed

/-- The same of any other target, where the address in the version of the target's root is
the place and the locations of the reference name it. -/
theorem through_led {st : State σ} {S : Store} {v : SValuation} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} {h : Held} {rty : σ.Ty} (other : t.capture ≠ .plain) (chosen : t.selected v (evalAll σ v st) = true)
    (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty)
    (selected : selectedPlace σ S (contentIndex (evalAll σ v st)) rty h (path.canonical st.canon) = some p)
    (address : backedAddress S σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
      (t.capture.below ++ path.canonical st.canon) = some p)
    (within : heldWithin σ st v t (t.capture.source (st.canon ref)) = true) :
    throughPlace σ st v S ref t path = some p := by
  have is_ : (t.capture == .plain) = false := by simpa using other
  exact through_ways chosen content refers selected (by rw [ite_eq_right (by rw [is_]; decide)]; exact address)
    (by rw [within, Bool.or_true])

/-- A place that a version's path is known for is below the root. -/
private theorem below_root {src : RangeSource} {p0 e : Place} {parent : Option Held} (plain : src.projection = none)
    (known : (src.versionPath (some p0) parent e).isSome = true) : ∃ k, e = ⟨p0.root, p0.path ++ k⟩ := by
  obtain ⟨k, known⟩ := Option.isSome_iff_exists.1 known
  have lands := versionPath_lands known
  rw [plain] at lands
  obtain ⟨b, same, is_⟩ := lands
  cases same
  exact ⟨k, is_⟩

/-- A path through a reference to a run of an ordinary root, to an element of one or to
what a loop's header saved names the place of the store that the path leads to. `clear`
asks that the place is a part of an aggregate, in no map, and `strict` that no element of
a run is the root itself. -/
theorem through_own (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {t : RefTarget} {path : SPath} {p p0 : Place}
    {u : Owned} {h : Held} {rty : σ.Ty} (ok : TargetOk st t) (other : t.capture ≠ .plain)
    (own : st.formal? t.root = none) (here : v.place t.root = some p0)
    (chosen : t.selected v (evalAll σ v st) = true) (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (resolves : targetAt σ st v a.store t h rty = true)
    (selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) rty h (path.canonical st.canon) = some p)
    (got : ownedAt a.store p = some u)
    (clear : ∀ V k, ownedAt a.store p0 = some V → p = ⟨p0.root, p0.path ++ k⟩ → V.partAt k = true)
    (strict : ∀ b es ks, contentIn (evalAll σ v st) (st.canon (t.capture.source (st.canon ref))) = some (.range b es ks) →
      p0 ∉ es)
    (within : heldWithin σ st v t (t.capture.source (st.canon ref)) = true) :
    throughPlace σ st v a.store ref t path = some p := by
  refine through_led other chosen content refers selected ?_ within
  obtain ⟨p1, ver, base, here', at_, _, _, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rw [here] at here'
  cases here'
  have none_ : (⟨t.root, "", st.projectionOf t.root, []⟩ : RangeSource).projection = none := unprojected own
  have fixed : st.canon (st.canon ref) = st.canon ref := by
    obtain ⟨n, mem, name⟩ := node_of_content content
    have has_ := has_of_mem mem
    rw [name] at has_
    exact canon_of_has well has_
  have itself : t.capture.source (st.canon ref) = st.canon ref → t.capture.below = [] →
      (∀ e ∈ heldPlaces h, ∃ k, e = ⟨p0.root, p0.path ++ k⟩) →
      backedAddress a.store σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
        (t.capture.below ++ path.canonical st.canon) = some p := by
    intro same short below
    rw [same, short, List.nil_append]
    refine own_address covers own at_ here (by rw [fixed]; exact content) (by rw [fixed]; exact refers) selected got
      below clear fun b es ks is_ => strict b es ks ?_
    rw [same, fixed, content, is_]
  cases h with
  | owned _ => exact source.elim
  | range b es ks =>
    obtain ⟨run, _, _, parent, _, _, _, each⟩ := source
    have below : ∀ e ∈ heldPlaces (.range b es ks), ∃ k, e = ⟨p0.root, p0.path ++ k⟩ := fun e listed =>
      below_root none_ ((each e listed).2 "")
    have kind : t.capture.source (st.canon ref) = st.canon ref ∧ t.capture.below = [] := by
      cases capture : t.capture with
      | element _ _ =>
        rw [capture] at run
        simp [Capture.isRun, Capture.mode?] at run
      | _ => exact ⟨rfl, rfl⟩
    exact itself kind.1 kind.2 below
  | ref q0 ks =>
    rcases source with ⟨plain, _⟩ | ⟨saved, _, _, _, _, _, known⟩ | ⟨number, _⟩ |
        ⟨par, below, held, ty, element, _, from_, refers', ⟨ty', leads, sameTy⟩, first, held_⟩
    · exact absurd plain other
    · have below : ∀ e ∈ heldPlaces (.ref q0 ks), ∃ k, e = ⟨p0.root, p0.path ++ k⟩ := fun e listed => by
        cases List.mem_singleton.1 listed
        exact below_root none_ (known "")
      have kind : t.capture.source (st.canon ref) = st.canon ref ∧ t.capture.below = [] := by
        cases capture : t.capture with
        | element _ _ =>
          rw [capture] at saved
          simp [Capture.isSaved] at saved
        | _ => exact ⟨rfl, rfl⟩
      exact itself kind.1 kind.2 below
    · rw [heldWithin_ordinary within] at number
      cases number
    · have eq := laws.same_ty _ _ sameTy
      subst eq
      have has_ : st.has par = true := ok.operands par (by
        unfold RefTarget.operands Capture.operands
        rw [element]
        simp [Capture.parent?])
      have canon := canon_of_has well has_
      have whole := selected_join first leads selected got
      have source : t.capture.source (st.canon ref) = par := by
        rw [element]
        rfl
      have steps : t.capture.below = below := by
        rw [element]
        rfl
      rw [source, steps]
      refine own_address covers own at_ here (by rw [canon]; exact from_) (by rw [canon]; exact refers') whole got ?_
        clear fun b es ks is_ => strict b es ks ?_
      · intro e listed
        rcases held_ with ⟨b, es, ks', rfl, ⟨_, _, parent, _, _, _, each⟩, _⟩ | ⟨q', ks', rfl, parent, _, _, known⟩
        · exact below_root none_ ((each e listed).2 "")
        · cases List.mem_singleton.1 listed
          exact below_root none_ (known "")
      · rw [source, canon, from_, is_]

end FormsProof

end Kernel
