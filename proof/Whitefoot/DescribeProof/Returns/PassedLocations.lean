module

public import Whitefoot.StateProof.Header.SavedEntries

/-! # Locations of reference arguments at one call valuation [STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.HeaderPlaces StateProof.SavedInput

/-- The locations of a source name what its reference holds in the content of
the version `ver` of its root. -/
def SourceWithin {σ : StateSetting} (st : State σ) (v : SValuation) (src : RangeSource) (ver : String) : Prop :=
  src.within σ (v.place src.root) (src.projection.bind (contentIn (evalAll σ v st)))
    (contentIn (evalAll σ v st) src.ref) (st.tyOf src.ref) (st.tyOf ver) (contentValue (evalAll σ v st) ver) = true

/-- `SourceWithin` at the target selected for each reference the call passes. A
reference to the length of a selection of a map's entries holds a word of the
map's table, which no version has. -/
def PassedWithin {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) : Prop :=
  ∀ x r, info.refs.lookup x = some r →
    (∀ word : EntriesWord, contentIn (evalAll σ v st) (st.canon r) ≠ some word.held) →
    ∀ t ver, (st.targetsOf st.nodes.length (st.canon r)).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      st.rootVer t.root = some ver →
      SourceWithin st v (st.writeSource (st.locationsOf t) t.root (st.canon r)) ver

variable {σ : StateSetting} {st : State σ} {v : SValuation} {r ver : String} {t : RefTarget}

/-- Both alternatives keep the actual reference read. In particular a
missing value cannot stand for a selection with an empty key list. -/
inductive ArgumentLocation (st : State σ) (v : SValuation) (r : String) (t : RefTarget)
    (ver : String) : Prop where
  | ordinary {g : Held} {other : Option Owned}
      (canon : st.canon (st.canon r) = st.canon r)
      (read : contentIn (evalAll σ v st) (st.canon r) = some g)
      (names : NamesHeld σ (st.locationsOf t (st.canon r)) t.root (st.projectionOf t.root)
        (v.place t.root) ((st.projectionOf t.root).bind (contentIn (evalAll σ v st)))
        (st.tyOf ver) (st.tyOf (st.canon r)) g [contentValue (evalAll σ v st) ver, other])
  | entries {p : Place} {keys : Prelude.KeySet} {selectors : List Place}
      {el view : σ.Ty} {other : Option Owned}
      (read : contentIn (evalAll σ v st) (st.canon r) = some ((Sel.entries p keys).capture selectors))
      (names : NamesSelection st t (st.canon r) (v.place t.root)
        (t.projection.bind (contentIn (evalAll σ v st))) (st.tyOf ver) p el
        [contentValue (evalAll σ v st) ver, other])
      (projection : st.projectionOf t.root = t.projection)
      (apart : ApartIn (t.projection.bind (contentIn (evalAll σ v st))))
      (href : (st.tyOf (st.canon r)).bind σ.referent = some view)
      (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
      (proj : t.projection.isSome = true → ((st.tyOf ver).bind σ.element).isSome = true)

/-- Recover the projection checks at the argument valuation. In particular
a projected selection with no keys still has a typed root and a disjoint
entry capture. -/
theorem ArgumentLocation.of_selection (laws : StateLaws σ) {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) (version : st.rootVer t.root = some ver)
    {p : Place} {keys : Prelude.KeySet} {selectors : List Place}
    {el view : σ.Ty} {other : Option Owned}
    (read : contentIn (evalAll σ v st) (st.canon r) = some ((Sel.entries p keys).capture selectors))
    (names : NamesSelection st t (st.canon r) (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v st))) (st.tyOf ver) p el
      [contentValue (evalAll σ v st) ver, other])
    (projection : st.projectionOf t.root = t.projection)
    (href : (st.tyOf (st.canon r)).bind σ.referent = some view)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el) :
    ArgumentLocation st v r t ver := by
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ version)
  have current := versionOf_of_agreement laws agree
  refine .entries read names projection ?_ href viewed elem ?_
  · intro b es ks captured
    rw [← projection] at captured
    cases hp : st.projectionOf t.root with
    | none => rw [hp] at captured; cases captured
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hp
      rw [hp] at captured
      exact versionOf_apart current formal captured
  · intro projected
    obtain ⟨c, hp⟩ := Option.isSome_iff_exists.1 projected
    obtain ⟨d, formal, mode, _⟩ := projection_formal (projection.trans hp)
    obtain ⟨_, _, _, _, _, _, _, typed, _⟩ := names
    obtain ⟨_, _, _, _, _, _, _, element, _⟩ := versionOf_projected current formal mode typed
    rw [typed, Option.bind_some, element]
    rfl

theorem ArgumentLocation.within (laws : StateLaws σ) (wf : st.WellFormed = true)
    (loc : ArgumentLocation st v r t ver) :
    SourceWithin st v (st.writeSource (st.locationsOf t) t.root (st.canon r)) ver := by
  cases loc with
  | ordinary canon read names =>
    unfold SourceWithin
    dsimp only [State.writeSource, State.rangeSource]
    rw [canon, read]
    exact names.within laws (st.canon r) List.mem_cons_self
  | entries read names projection apart href viewed elem proj =>
    exact names.sourceWithin laws wf projection apart read href viewed elem proj

/-- The same argument location justifies a through write at this
valuation. The act still checks reference validity independently. -/
theorem ArgumentLocation.heldWithin (laws : StateLaws σ) (wf : st.WellFormed = true)
    (loc : ArgumentLocation st v r t ver) (version : st.rootVer t.root = some ver)
    (ordinary : t.entriesLength = false) :
    Kernel.heldWithin σ st v t r = true := by
  have within := loc.within laws wf
  unfold SourceWithin at within
  dsimp only [State.writeSource, State.rangeSource] at within
  unfold Kernel.heldWithin
  dsimp only [State.writeSource, State.rangeSource]
  rw [version, Option.any_some, ordinary]
  cases loc with
  | ordinary canon _ _ => rw [canon] at within; exact within
  | entries _ _ _ _ href _ _ _ =>
    obtain ⟨_, ty, _⟩ := Option.bind_eq_some_iff.1 href
    rw [Growing.canon_of_has wf (has_of_tyOf ty)] at within
    exact within

theorem passedWithin_of_locations (laws : StateLaws σ) (wf : st.WellFormed = true) {info : CallInfo σ}
    (locations : ∀ x r, info.refs.lookup x = some r →
      (∀ word : EntriesWord, contentIn (evalAll σ v st) (st.canon r) ≠ some word.held) →
      ∀ t ver, (st.targetsOf st.nodes.length (st.canon r)).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
        st.rootVer t.root = some ver → ArgumentLocation st v r t ver) :
    PassedWithin st info v := by
  intro x r passed ordinary t ver selected version
  exact (locations x r passed ordinary t ver selected version).within laws wf

end Kernel.DescribeProof.Returns
