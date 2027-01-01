import Whitefoot.DescribeProof.Expressions.PlaceCuts
import Whitefoot.SafetyProof.EdgeResults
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

section Places

/-- On the edge of a member, a place found with no reference has at its cut the value, the
type and the steps its walk needs. What is asked of the edge is that a payload step's
variant is settled before the place is used. -/
example (T : EdgeTyping R src f fn W) (facts : EdgeFacts R src f fn W) (plain : reach.redirect = [])
    {Q : Type} {start : Row Q} {initial : Store}
    (V : ViewArrivals W f.readAct reach start initial Valid)
    (reading : EdgePremises W (viewWalking (fn := fn) T plain V) fn rd q written)
    (settles : PayloadsSettledOn rd W) {p : Tree} {at_ : PlaceAt} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : EdgeFound W f fn rd q written p at_ later st c out)
    (direct : at_.through = none) {r : String} (root : at_.root = some r) (use : at_.InUse st later)
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) st c v) {kp : KeyedPlace}
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (p.kids.drop 1)) st c v kp)
    {u : Owned} (here : ownedAt c.store (Place.binding f.readAct r) = some u) :
    (ownedAt c.store kp.place).isSome = true := by
  obtain ⟨_, _, own⟩ := own_base reading settles cut direct r root use v holds covers kp reached u here
  rcases reached with ⟨r', _, root', says⟩ | ⟨_, goes, _⟩
  · cases root.symm.trans root'
    obtain ⟨_, _, found⟩ := FormsProof.steps_select facts.laws (ks := []) says own.here own.typed own.selects own.leads own.holds
    rw [found]
    rfl
  · cases direct.symm.trans goes

end Places

section Site

open SiteEdges StateProof.SourceEdges StateProof.Extend

/-- The induction applies to the edges a site judges. Their facts come from the
source and the judgment; the key sets of parameters stay a premise. -/
example {parts : SiteParts R} {fr : Frame SourcePt} {ms : List SoloMember} {D : SPt → Prop} {Q : Type}
    {start : Row Q} {initial : Store}
    {B : SiteState (R.source src) → ArrivalAt (siteStateSetting (R.source src)) → (SValuation → Prop) → Prop}
    (undeclared : ∀ path row, (R.params src).callee (R.source src) path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared (R.source src) row = none)
    (reads : SiteReads (R.source src) (R.params src) (Code.consts (P := SourcePt) (R.code src)))
    (laws : StateLaws (siteStateSetting (R.source src))) (found : (R.source src).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source src) (R.params src)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params src) (R.source src) fn ms)
      (siteJudge (R.params src) (R.source src) fn ms) D)
    (plain : reach.redirect = [])
    {Valid : List RowEvent → SiteState (R.source src) → ArrivalAt (siteStateSetting (R.source src)) → Prop}
    {rd : ActReads (siteStateSetting (R.source src))} :
    let W := SiteEdges.siteSource (R.params src) (R.source src) fn ms D (SPt.of fr.point) B fun _ _ _ _ _ => True
    ∀ V : ViewArrivals (R := siteReader R parts) (src := src) W fr.readAct reach start initial Valid,
      (∃ tree depth, (tree, rd, depth, q, written) ∈
        rowReads (R.params src) (siteSourceParams (R.source src) (R.params src)) (R.source src) fn fr.point) →
      KeysKept (R := siteReader R parts) (src := src) W rd →
      ∃ T, EdgePremises (R := siteReader R parts) (src := src) W
        (viewWalking (R := siteReader R parts) (src := src) (fn := fn) T plain V) fn rd q written := by
  intro W V listed keys
  exact ⟨_, viewPremises (R := siteReader R parts) (src := src)
    (SiteEdges.judged_facts undeclared reads laws found starts F) plain V listed (fun _ => ⟨[], trivial⟩) keys⟩

end Site

end Kernel.FirstRowView
