module

public import Whitefoot.StateCall

/-! # Locations of reference arguments at one call valuation [STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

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

end Kernel.DescribeProof.Returns
