module

public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.Expressions.LedPlaces

/-!
# What a read of a found place takes, at any cut (part L8, #2200)

`reads_at` gives `ReadsAt` of a place the state names (`PlaceAt.Is`) and that holds a
value, at one state and arrival: it asks nothing of how the edge began or of the acts
before, so it serves the point and a call's continuation, before other operands and after
them. What it takes besides is of three pieces, which the callers name:

- of a parameter's referent, that the parameter may be used, that it has what it captured
  at entry, and that its path leads where the version's does (`led_forms`);
- of a reference a binding holds, that it selects one target that resolves and a read finds;
- that what a reference refers to is typed (`ReferentThere`).

That the value has its path's type (`selected_value_typed`) and that the root's own binding holds
no reference (`holder_of_below`) follow.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

theorem owned_of_get {S : Store} {p : Place} {u : Owned} (got : S.get? p = some (.owned u)) : ownedAt S p = some u := by
  unfold ownedAt
  rw [got]

/-- The part of a place a path selects starts at one of the places the reference holds. -/
theorem selected_below {S : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {path : SPath} {p : Place}
    (selects : selectedPlace σ S idx ty h path = some p) :
    ∃ e, ((∃ ks, h = .ref e ks) ∨ ∃ b es ks, h = .range b es ks ∧ e ∈ es) ∧ e.covers p = true := by
  have under : ∀ {e : Place} {el : σ.Ty} {tail : SPath}, (if tail.isEmpty then some e else do
      let w ← ownedAt S e
      let (q, _) ← walkPath σ idx w el tail
      return (⟨e.root, e.path ++ q⟩ : Place)) = some p → e.covers p = true := by
    intro e el tail is
    split at is
    · cases is
      exact covers_self _
    · obtain ⟨w, _, is⟩ := Option.bind_eq_some_iff.1 is
      obtain ⟨⟨q, t⟩, _, is⟩ := Option.bind_eq_some_iff.1 is
      cases is
      exact covers_iff.2 ⟨rfl, List.prefix_append _ _⟩
  unfold selectedPlace at selects
  cases h with
  | owned => cases selects
  | ref e ks => exact ⟨e, .inl ⟨ks, rfl⟩, under selects⟩
  | range b es ks =>
    cases path with
    | nil => cases selects
    | cons s rest =>
      cases s with
      | field => cases selects
      | payload => cases selects
      | index i =>
        dsimp only at selects
        obtain ⟨z, _, selects⟩ := Option.bind_eq_some_iff.1 selects
        obtain ⟨_, _, selects⟩ := Option.bind_eq_some_iff.1 selects
        obtain ⟨el, _, selects⟩ := Option.bind_eq_some_iff.1 selects
        cases at_ : es[z.toNat]? with
        | none => simp [derefStep, at_] at selects
        | some e =>
          simp only [derefStep, at_, Option.map_some] at selects
          exact ⟨e, .inr ⟨b, es, ks, rfl, List.mem_of_getElem? at_⟩, under selects⟩

/-- What a path selects from a reference to typed values has the path's type. -/
theorem selected_value_typed (laws : StateLaws σ) {S : Store} {idx : String → Option Int} {ty t : σ.Ty} {h : Held}
    {path : SPath} {p : Place} {u : Owned} (there : ReferentThere σ S ty h)
    (selects : selectedPlace σ S idx ty h path = some p) (leads : pathTy σ ty path = some t)
    (got : S.get? p = some (.owned u)) : σ.typed u t = true := by
  have under : ∀ {e : Place} {el : σ.Ty} {tail : SPath} {w : Owned}, ownedAt S e = some w → σ.typed w el = true →
      pathTy σ el tail = some t → (if tail.isEmpty then some e else do
        let w ← ownedAt S e
        let (q, _) ← walkPath σ idx w el tail
        return (⟨e.root, e.path ++ q⟩ : Place)) = some p → σ.typed u t = true := by
    intro e el tail w held typed leads is
    split at is
    · next none_ =>
      cases is
      obtain rfl := List.isEmpty_iff.1 none_
      cases leads
      rw [owned_of_get got] at held
      cases held
      exact typed
    · obtain ⟨w', held', is⟩ := Option.bind_eq_some_iff.1 is
      rw [held] at held'
      cases held'
      obtain ⟨⟨q, t'⟩, walk, is⟩ := Option.bind_eq_some_iff.1 is
      cases is
      have same := Writes.walk_type walk
      rw [leads] at same
      cases same
      obtain ⟨whole, root, at_⟩ := rel_get?_owned (r := e.root) (path := e.path) (ownedAt_get held)
      obtain ⟨whole', root', at'⟩ := rel_get?_owned (r := e.root) (path := e.path ++ q) got
      rw [root] at root'
      cases root'
      rw [rel_at?_append, at_, Option.bind_some] at at'
      exact laws.parts idx w el tail q t u typed walk at'
  obtain ⟨_, content, there⟩ := there
  unfold selectedPlace at selects
  cases h with
  | owned => exact there.elim
  | ref e ks => exact under content (typed_of_typedHeld there) leads selects
  | range b es ks =>
    obtain ⟨_, _, el, element, each⟩ := there
    cases path with
    | nil => cases selects
    | cons s rest =>
      cases s with
      | field => cases selects
      | payload => cases selects
      | index i =>
        dsimp only at selects
        obtain ⟨z, _, selects⟩ := Option.bind_eq_some_iff.1 selects
        obtain ⟨_, _, selects⟩ := Option.bind_eq_some_iff.1 selects
        obtain ⟨el', element', selects⟩ := Option.bind_eq_some_iff.1 selects
        rw [element] at element'
        cases element'
        have leads : pathTy σ el rest = some t := by
          simpa only [pathTy, element, Option.bind_some] using leads
        cases at_ : es[z.toNat]? with
        | none => simp [derefStep, at_] at selects
        | some e =>
          simp only [derefStep, at_, Option.map_some] at selects
          obtain ⟨w, held, typed⟩ := each e (List.mem_of_getElem? at_)
          exact under held (typed_of_typedHeld typed) leads selects

/-- A root with an owned value at or below its place holds no reference. -/
theorem holder_of_below {a : ArrivalAt σ} {root : String} {p0 p : Place} {u : Owned} (at_ : a.place root = some p0)
    (below : p0.covers p = true) (got : a.store.get? p = some (.owned u)) : holderValid a root = true := by
  obtain ⟨same, more, path⟩ := covers_iff.1 below
  obtain ⟨r, pp⟩ := p
  dsimp only at same path
  subst same path
  obtain ⟨whole, rooted, part⟩ := rel_get?_owned got
  rw [rel_at?_append] at part
  obtain ⟨w, here, _⟩ := Option.bind_eq_some_iff.1 part
  have stored : a.store.get? p0 = some (.owned w) := rel_get?_of_root (path := p0.path) rooted here
  unfold holderValid
  rw [at_, Option.all_some, stored, Option.all_some]
  rfl

/-- A place found below a parameter's referent may be read there, where the parameter may be
used, has what it captured, and leads to that place. -/
theorem formal_reads_at (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {root : String} {path : SPath} {p : Place} {u : Owned} {d : FormalReads}
    (formal : st.formal? root = some d) (valid : formalValid st a root = true)
    (captured : a.capture d = contentIn (evalAll σ v st) d.capture) (leads : formalPlace σ st v a root path = some p)
    (there : ∀ h ty, a.capture d = some h → (st.rootVer root).bind st.tyOf = some ty → ReferentThere σ a.store ty h)
    (got : a.store.get? p = some (.owned u)) : FormalReadAt σ st v a root path p u d := by
  have way := leads
  unfold formalPlace at way
  obtain ⟨d', known, way⟩ := Option.bind_eq_some_iff.1 way
  rw [formal] at known
  cases known
  obtain ⟨ty, type, way⟩ := Option.bind_eq_some_iff.1 way
  obtain ⟨h, capture, way⟩ := Option.bind_eq_some_iff.1 way
  refine ⟨fun t versioned => ?_, valid, ?_, captured, leads⟩
  · obtain ⟨ver, ty', at_, typed, leads'⟩ := versionType_spec versioned
    rw [at_, Option.bind_some, typed] at type
    cases type
    exact selected_value_typed laws (there h ty capture (by rw [at_, Option.bind_some, typed])) way
      (by rw [pathTy_canonical]; exact leads') got
  · obtain ⟨ver, at_, _⟩ := Option.bind_eq_some_iff.1 type
    obtain ⟨p0, place, agrees⟩ := covers.2.2.2.1 (root, ver) (StateProof.mem_of_lookup _ at_)
    dsimp only at place agrees
    have holds := versionOf_of_agreement laws agrees
    unfold VersionOf at holds
    rw [formal] at holds
    obtain ⟨h', _, content, _, captureOf, _⟩ := holds
    rw [← captured, capture] at content
    cases content
    refine holder_of_below place ?_ got
    obtain ⟨e, from_, below⟩ := selected_below way
    suffices above : p0.covers e = true from
      covers_iff.2 ⟨(covers_iff.1 below).1.trans (covers_iff.1 above).1, (covers_iff.1 above).2.trans (covers_iff.1 below).2⟩
    unfold captureTyped at captureOf
    rcases from_ with ⟨ks, rfl⟩ | ⟨b, es, ks, rfl, mem⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at captureOf
      rw [captureOf.1.2]
      exact covers_self _
    · simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, List.all_eq_true] at captureOf
      obtain ⟨⟨⟨⟨_, base⟩, _⟩, _⟩, _, _, each⟩ := captureOf
      rw [base]
      exact (each e mem).1

/-- What a read of a found place takes. -/
theorem reads_at (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {q : PlaceAt} {p : Place} {u : Owned} (is_ : q.Is st a v p) (got : a.store.get? p = some (.owned u))
    (parameter : ∀ r d, q.root = some r → st.formal? r = some d → formalValid st a r = true ∧
      a.capture d = contentIn (evalAll σ v st) d.capture ∧ formalPlace σ st v a r q.path = some p ∧
      ∀ h ty, a.capture d = some h → (st.rootVer r).bind st.tyOf = some ty → ReferentThere σ a.store ty h)
    (reference : q.root = none → ∀ ref h t ty, q.through = some ref → contentIn (evalAll σ v st) (st.canon ref) = some h →
      st.tyOf (st.canon ref) = some t → σ.referent t = some ty → ReferentThere σ a.store ty h ∧
        (st.holdersOf ref ≠ [] → heldReferenceValid st a v ref = true →
          SelectedSource σ st v a.store ref h ty ∧ TargetKept σ st v ref)) :
    ReadsAt st a v q p u := by
  refine ⟨fun r root d formal => ?_, fun root ref through => ?_⟩
  · obtain ⟨valid, captured, leads, there⟩ := parameter r d root formal
    exact formal_reads_at laws covers formal valid captured leads there got
  · obtain ⟨⟨t, _, place⟩, valid, temporary⟩ := is_.2 ref through
    obtain ⟨h, rty, content, refers⟩ := through_held place
    obtain ⟨tr, type, refers'⟩ := Option.bind_eq_some_iff.1 refers
    obtain ⟨there, held⟩ := reference root ref h tr rty through content type refers'
    have both : SelectedSource σ st v a.store ref h rty ∧ TargetKept σ st v ref := by
      by_cases unheld : st.holdersOf ref = []
      · obtain ⟨target, one, at_, kept, _⟩ := temporary unheld h tr rty content type refers'
        refine ⟨⟨target, one, at_⟩, fun other chosen => ?_⟩
        rw [one] at chosen
        cases chosen
        exact kept
      · refine held unheld ?_
        have valid := valid
        unfold referenceValid at valid
        rcases Bool.or_eq_true_iff.1 valid with one | one
        · exact one
        · exact absurd (temporary_unheld (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 one).1).1) unheld
    exact ⟨valid, h, rty, content, refers, both.1, both.2, fun ty leads =>
      selected_value_typed laws there (selected_through content refers place) leads got⟩

end FormsProof

end Kernel
