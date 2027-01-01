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

theorem passedWithin_of_locations (laws : StateLaws σ) (wf : st.WellFormed = true) {info : CallInfo σ}
    (locations : ∀ x r, info.refs.lookup x = some r →
      (∀ word : EntriesWord, contentIn (evalAll σ v st) (st.canon r) ≠ some word.held) →
      ∀ t ver, (st.targetsOf st.nodes.length (st.canon r)).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
        st.rootVer t.root = some ver → ArgumentLocation st v r t ver) :
    PassedWithin st info v := by
  intro x r passed ordinary t ver selected version
  exact (locations x r passed ordinary t ver selected version).within laws wf

end Kernel.DescribeProof.Returns
