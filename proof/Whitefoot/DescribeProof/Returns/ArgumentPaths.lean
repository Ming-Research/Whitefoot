module

public import Whitefoot.DescribeProof.WaysKept.Paths
public import Whitefoot.DescribeProof.WaysKept.Written
public import Whitefoot.EntryReturnStatements

/-! # Paths at the end of argument evaluation -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open HeldReferences Kernel.WaysKept

/-- The written arguments and the starts of the reads have a common
typing. Everything here is evaluated in the caller before the call. -/
def ArgumentPaths {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∃ A, Aligned σ a.store A ∧
    (∀ arg t rty, σ.referent t = some rty →
      ∀ d, WritesPlace σ st info v a.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp) ∧
    ∀ name r, info.refs.lookup name = some r → ∀ h tr ty,
      contentIn (evalAll σ v st) (st.canon r) = some h →
      st.tyOf (st.canon r) = some tr → σ.referent tr = some ty →
      ∀ tg, (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      targetAt σ st v a.store tg h ty = true → WalkPlaced st v a.store A tg h

/-- The missing case of the prefix induction is a program forming an
entries view. Use only the calling machine and the valuation there. -/
def EntrySelectionPaths : Prop :=
  BeforeReads fun R src env start m prior =>
    (∃ p S acts, (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
      ∃ act ∈ acts, act.selectsEntries = true) →
    R.Described src env start (m :: prior) → RowPassesArguments R src env start m prior →
    ∀ s g strand, Ready m s g → m.strand? s = some strand →
    ∀ q pre info post st inputs a args, ArgumentsAt R src m prior s g q pre info post st inputs a args →
    ∀ store events entry passed dests resume,
      execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] =
        .ok store events (.call entry passed dests resume) →
      ArgumentsGiven R src m s g st pre info (R.reading src m prior s g) inputs store events
        (.call entry passed dests resume) a args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a v →
      (∀ w ∈ callPlaces (R.setting src) (st.applyAll pre) info v a.store,
        attributedWrite (st.applyAll pre) a w.1 w.2 = true) →
      ArgumentPaths (st.applyAll pre) info v a

end Kernel.DescribeProof.Returns
