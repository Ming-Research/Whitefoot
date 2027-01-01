import Whitefoot.SafetyProof.FirstRowOperands

/-! # The operands of a member's first row along the edge a site judges [PAR-1] -/

namespace Kernel.FirstRowView

open DescribeProof StateProof MemberEntry

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {fn : SourceFn} {W : EdgeSource (R.setting src)}
  {reach : StrandReach} {Valid : List RowEvent → State (R.setting src) → ArrivalAt (R.setting src) → Prop}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree} {fuel : Nat} {ns : List Tree}
  {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
  {later : List (Act (R.setting src))} {ps : List (List (Act (R.setting src)) × String)}
  {own : ActId} {w : MemberAt} {s t : Store} {events : List RowEvent}

/-- The values a member's executed row read are those the site's names hold. -/
example (T : EdgeTyping R src f fn W) (plain : reach.redirect = [])
    (V : ViewArrivals W f.readAct reach (operandRow R src f rd.names fuel ns) b.store Valid)
    (H : OperandWalk T plain V q written ps later st held)
    (base : f.readAct = w.base) (store : b.store = s.renamed (w.exchange own))
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (names : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    {hs : List Held} {ws : List Owned} (owned : ownedAll hs = some ws)
    (path : RowPrefix reach (argumentHomes w own (withAtoms (R.params src) (R.source src) own rd.names fuel ns
      fun xs => .finish (.goto xs))) s (.finish (.goto hs)) t events) :
    ∃ c out, ActsTaken _ st (ps.flatMap (·.1)) b c held out ∧
      W.At later (st.applyAll (ps.flatMap (·.1))) c out ∧
      ∀ v, out v → CoversUnder _ (st.applyAll (ps.flatMap (·.1))) c v →
        ∀ x u, (x, u) ∈ (ps.map (·.2)).zip ws →
          OperandHolds _ (st.applyAll (ps.flatMap (·.1))) v x (.owned u) := by
  obtain ⟨c, out, taken, _, on, holds⟩ := H.member base store acts names owned path
  exact ⟨c, out, taken, on, holds⟩

/-- Where the row stops for an operation's reason, the act that stops it is
undefined at the cut before it. -/
example (T : EdgeTyping R src f fn W) (plain : reach.redirect = [])
    (V : ViewArrivals W f.readAct reach (operandRow R src f rd.names fuel ns) b.store Valid)
    (H : OperandWalk T plain V q written ps later st held)
    (base : f.readAct = w.base) (store : b.store = s.renamed (w.exchange own))
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (names : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    {why : String} (owner : stuckOwner why = some .operations)
    (path : RowPrefix reach (argumentHomes w own (withAtoms (R.params src) (R.source src) own rd.names fuel ns
      fun xs => .finish (.goto xs))) s (.outside why) t events) :
    ∃ pre rest act post c out, ps.flatMap (·.1) = pre ++ rest ++ act :: post ∧
      ActsTaken _ st pre b c held out ∧
      ∀ v, out v → CoversUnder _ (st.applyAll pre) c v → UndefinedBefore _ (st.applyAll pre) v pre rest act :=
  H.memberStops base store acts names owner path

end Kernel.FirstRowView
