import Whitefoot.SafetyProof.MemberBinder
import Whitefoot.DescribeProof.RootTypes.Placed
import Whitefoot.SourceSites

namespace Probe.MemberBinder
open Kernel Kernel.StateProof Kernel.StateProof.HeaderBinder

/-- A later iteration starts with the old valuation and a new home.
The caller has no back edge or coverage at that home. -/
example {σ : StateSetting} (hl : StateLaws σ) {s T : State σ}
    {a : ArrivalAt σ} {w : SValuation} {b : Counted} {lo hi : String} {ty : σ.Ty}
    {terms : String → Term} {ordered : Bool} (hw : s.WellFormed = true)
    (hw' : T.WellFormed = true) (added : BinderAdded s b ty terms (BinderFact b terms lo hi ordered) T)
    (fresh : s.has b.value = false) (val : ∀ x, b.value ≠ entryVerName x)
    (ver : ∀ x, b.ver ≠ entryVerName x) (localRoot : ∀ e ∈ s.known, e.1 ≠ b.root)
    (noEntry : s.has (entryVerName b.root) = false) {l u : SVal}
    (low : (⟨lo, .val l, ty⟩ : SNode σ) ∈ s.nodes) (high : (⟨hi, .val u, ty⟩ : SNode σ) ∈ s.nodes)
    {lower upper : Int} {k : Nat}
    (lv : contentIn (evalAll σ w s) lo = some (.owned (.int 64 false lower)))
    (uv : contentIn (evalAll σ w s) hi = some (.owned (.int 64 false upper)))
    (prior : CoversUnder σ s a w) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    {child : ArrivalAt σ} (entry : child.entry = a.entry) (route : child.took = a.took)
    (places : ∀ x, x ≠ b.root → child.place x = a.place x)
    (constants : ConstantsKept σ.toRelSetting a.store child.store)
    (reads : ReadsKept s (evalAll σ w s) a child (· == b.root))
    {f : SourceFn} {q : SPos} {pi : PosInfo} {h : HeaderInfo}
    (counts : DescribeProof.RootTypes.Counts f q h) (counter : h.counted = some b)
    (position : posInfo f q = some pi)
    {y : StrandId} (home : child.place b.root = some (.binding (y,0) b.root))
    (get : child.store.root? (.binding (y,0) (loopBinder pi.stmt q)) = some (.owned (.int 64 false (lower + k))))
    (typed : typedHeld σ (.owned (.int 64 false (lower + k))) ty = true)
    (inside : lower + k < upper) :
    CoversUnder σ T child
      (({w with place := child.place} : SValuation).supply [(b.value, some (.owned (.int 64 false (lower + k))))]) := by
  rw [← MemberEntry.countedRoot counts counter position] at get
  exact MemberEntry.independentBinder hl hw hw' added fresh val ver localRoot noEntry low high lv uv
    prior free entry route places constants reads home get typed inside

end Probe.MemberBinder
