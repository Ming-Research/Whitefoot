module

public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Edges
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.SourceSites

@[expose] public section


namespace Kernel.MemberEntry
open StateProof StateProof.HeaderBinder

/-- The header and launch qualify the same binder by its body position. -/
theorem countedRoot {f : SourceFn} {q : SPos} {pi : PosInfo} {h : HeaderInfo} {b : Counted}
    (counts : DescribeProof.RootTypes.Counts f q h) (counter : h.counted = some b)
    (position : posInfo f q = some pi) : b.root = loopBinder pi.stmt q := by
  obtain ⟨s, x, found, _, binds, root, _⟩ := counts b counter
  unfold posInfo at position
  rw [found, Option.map_some] at position
  cases position
  change b.root = binderName ((bindsIn s.stmt 0).headD "") (q ++ [0])
  rw [binds]
  exact root

#print axioms countedRoot

/-- A later iteration starts with the old valuation and a new home.
The caller has no back edge or coverage at that home. -/
theorem independentBinder {σ : StateSetting} (hl : StateLaws σ) {s T : State σ}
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
    {y : StrandId} (home : child.place b.root = some (.binding (y,0) b.root))
    (get : child.store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k))))
    (typed : typedHeld σ (.owned (.int 64 false (lower + k))) ty = true)
    (inside : lower + k < upper) :
    CoversUnder σ T child
      (({w with place := child.place} : SValuation).supply [(b.value, some (.owned (.int 64 false (lower + k))))]) :=
by
  let v : SValuation := { w with place := child.place }
  have same : evalAll σ v s = evalAll σ w s :=
    evalAll_place_fresh w child.place (root := b.root)
      (fun x ne => (places x ne).trans (congrFun prior.2.1.symm x)) s free
  have kept : CoversExcept σ s child v (· == b.root) := by
    refine ⟨prior.1.trans route.symm, rfl, prior.2.2.1, ?_, ?_⟩
    · intro r mem other
      obtain ⟨p, atP, agree⟩ := prior.2.2.2.1 r mem
      refine ⟨p, (places _ (beq_eq_false_iff_ne.mp other)).trans atP, ?_⟩
      rw [same, entry]
      exact rootAgreement_store (reads r mem other p atP) agree
    · rw [entry]
      exact factsHold_of_agreement (v := w) (w := v) hw (fun n _ => by rw [same]) (fun _ _ h => h)
        (fun _ _ _ _ => rfl) constants prior.2.2.2.2
  refine HeaderBinder.binder_at (w := v) hl hw hw' added fresh val ver localRoot low high
    (by rw [same]; exact lv) (by rw [same]; exact uv) home get typed
    (by omega) (fun _ => Int.le_of_lt inside) kept ?_
  simp [noEntry]

#print axioms independentBinder

end Kernel.MemberEntry
