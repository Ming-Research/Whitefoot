module

public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.SafetyProof.FirstRowView
public import Whitefoot.SafetyProof.MemberArguments

/-!
# The operands of a member's first row, along the edge a site judges [PAR-1]

`argumentHomes` is the part of a member's row that evaluates its operands. From
the store in the names of the activation that reached the member, the source's
operands are evaluated to the same values, or stop for the same reason
(`viewedArguments`). The general induction over operands goes along the site's
edge beside that source row (`OperandWalk`), and its one evaluation gives both
consequences: the names of the operands hold the values the executed row read,
and a stop of an operation is at an undefined act.
-/

@[expose] public section


namespace Kernel.FirstRowView

open DescribeProof

/-! ## The executed operands and the source's -/

section View

variable {own : ActId} {w : MemberAt} {reach : StrandReach} {prm : RowParams} {src : Source}
  {scope : List (String × String)} {fuel : Nat} {args : List Tree} {s t : Store} {events : List RowEvent}

/-- Relocating the accesses alone relates an operand row to the source's: what
a continuation is given is renamed once, where the source reads it. -/
theorem argumentHomes_along {g f : Root → Root} (names : w.Reads own g f)
    {C : Control (List Held) → Control (List Held) → Prop} {k : List Held → Row SourcePt} {r r' : Row (List Held)}
    (along : RowsAlong.Along f C r r') : ∀ {start : Row SourcePt}, MemberEntry.Arguments k start r →
      RowAlong g (MemberAt.Sound g f) (fun _ _ => False) C (MemberEntry.argumentHomes w own r) r' := by
  have to := names.place
  induction along with
  | read p h ih =>
    intro start same
    cases same with
    | read _ rest =>
      rw [← to p]
      exact .read _ fun v hv => by
        have hv : v.renamed g = v.renamed f := hv
        rw [hv]
        exact ih v trivial (rest v)
  | consume p mark h ih =>
    intro start same
    cases same with
    | consume _ _ rest =>
      rw [← to p]
      exact .consume _ mark fun v hv => by
        have hv : v.renamed g = v.renamed f := hv
        rw [hv]
        exact ih v trivial (rest v)
  | write => intro _ same; cases same
  | claim => intro _ same; cases same
  | outside why => intro _ _; exact .outside why
  | refused h => exact h.elim
  | finish h => intro _ _; exact .finish h

/-- What the source's operand row ends with, given the values of the member's. -/
def SameValues (w : MemberAt) (own : ActId) (c c' : Control (List Held)) : Prop :=
  ∀ hs, c = .goto hs → c' = .goto (hs.map (Held.renamed (w.inBase own)))

theorem viewedArguments (plain : reach.redirect = [])
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (held : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own) :
    ResultAlong (w.exchange own) (MemberAt.Sound (w.exchange own) (w.inBase own)) (fun _ _ => False)
      (SameValues w own)
      (execRow reach (MemberEntry.argumentHomes w own
        (withAtoms prm src own scope fuel args fun hs => .finish (.goto hs))) s [])
      (execRow reach (withAtoms prm src w.base scope fuel args fun hs => .finish (.goto hs))
        (s.renamed (w.exchange own)) []) := by
  have along : RowsAlong.Along (w.inBase own) (SameValues w own)
      (withAtoms prm src own scope fuel args fun hs => .finish (.goto hs))
      (withAtoms prm src w.base scope fuel args fun hs => .finish (.goto hs)) :=
    RowsAlong.atoms_along (w.inBase_own own) args fun hs => .finish fun xs same => by cases same; rfl
  have rows := argumentHomes_along (g := w.exchange own) (f := w.inBase own) (w.reads own id) along
    (MemberEntry.arguments (k := fun _ => .outside ""))
  exact rows.run (swapOwner_rootMap _ _) (fun _ _ same => swapOwner_injective _ _ same) (fun _ => rfl) plain []
    (viewedStore acts held)

theorem viewedValues (plain : reach.redirect = [])
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (held : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own) {hs : List Held}
    (path : RowPrefix reach (MemberEntry.argumentHomes w own
      (withAtoms prm src own scope fuel args fun hs => .finish (.goto hs))) s (.finish (.goto hs)) t events) :
    ∃ u, execRow reach (withAtoms prm src w.base scope fuel args fun hs => .finish (.goto hs))
        (s.renamed (w.exchange own)) [] =
          .ok u (events.map (RowEvent.renamed (w.exchange own))) (.goto (hs.map (Held.renamed (w.inBase own)))) ∧
      NamedAs (w.exchange own) (MemberAt.Sound (w.exchange own) (w.inBase own)) t u := by
  have both := viewedArguments (prm := prm) (src := src) (scope := scope) (fuel := fuel) (args := args) plain acts held
  rw [path.runs] at both
  generalize execRow reach (withAtoms prm src w.base scope fuel args fun hs => .finish (.goto hs))
    (s.renamed (w.exchange own)) [] = result at both ⊢
  cases both with
  | ok _ stores ends =>
    cases ends hs rfl
    exact ⟨_, rfl, stores⟩

theorem viewedStop (plain : reach.redirect = [])
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (held : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own) {why : String}
    (path : RowPrefix reach (MemberEntry.argumentHomes w own
      (withAtoms prm src own scope fuel args fun hs => .finish (.goto hs))) s (.outside why) t events) :
    execRow reach (withAtoms prm src w.base scope fuel args fun hs => .finish (.goto hs))
      (s.renamed (w.exchange own)) [] = .stuck why := by
  have both := viewedArguments (prm := prm) (src := src) (scope := scope) (fuel := fuel) (args := args) plain acts held
  rw [path.runs] at both
  generalize execRow reach (withAtoms prm src w.base scope fuel args fun hs => .finish (.goto hs))
    (s.renamed (w.exchange own)) [] = result at both ⊢
  cases both with
  | stuck => rfl
  | refused bad => exact bad.elim

end View

/-! ## The source's operands along an edge -/

section Walk

/-- The operands of the source, ending with their values. -/
abbrev operandRow (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (scope : List (String × String))
    (fuel : Nat) (ns : List Tree) : Row (List Held) :=
  withAtoms (R.params src) (R.source src) f.readAct scope fuel ns fun hs => .finish (.goto hs)

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {fn : SourceFn} {W : EdgeSource (R.setting src)}
  {reach : StrandReach} {Valid : List RowEvent → State (R.setting src) → ArrivalAt (R.setting src) → Prop}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree} {fuel : Nat} {ns : List Tree}
  {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
  {later : List (Act (R.setting src))} {ps : List (List (Act (R.setting src)) × String)}

/-- The key sets a parameter's referent has, all along the edges [REF-1]. -/
def KeysKept (W : EdgeSource (R.setting src)) (rd : ActReads (R.setting src)) : Prop :=
  ∀ {st0 a0 inputs pre post a1 out v}, W.begins st0 a0 inputs → W.edge st0 (pre ++ post) →
    ActsTaken (R.setting src) st0 pre a0 a1 inputs out → out v →
    CoversUnder (R.setting src) (st0.applyAll pre) a1 v →
    ∀ r root p h, rd.referent r = some root → a1.place r = some p →
      (R.setting src).refValid a1.history p.root = true → a1.store.get? p = some h →
      ((st0.applyAll pre).rootVer r).isSome = true → formalValid (st0.applyAll pre) a1 root = true →
      h.selectors = rootKeys (st0.applyAll pre) a1 root

/-- What the induction reads of an edge, where the row and the arrivals have
one store. No stop of the row needs to be told apart there. -/
theorem viewPremises {Q : Type} {start : Row Q} {initial : Store} (facts : EdgeFacts R src f fn W)
    (plain : reach.redirect = []) (V : ViewArrivals W f.readAct reach start initial Valid)
    (reads : ∃ tree depth, (tree, rd, depth, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (stands : ∀ {acts st a held}, W.At acts st a held → ∃ recorded, W.row recorded acts st a held)
    (keys : KeysKept W rd) :
    EdgePremises W (viewWalking facts.toEdgeTyping plain V) fn rd q written where
  facts := facts
  reads := reads
  edge := fun on => on
  inRow := fun on _ => stands on
  keys := keys
  sets := fun apart => absurd trivial apart

/-- The source's operands stand where their acts, the next of the edge, begin.

- `given`, `atoms`: what the induction reads of the edge and gives of each atom.
- `made`, `typed`, `origins`, `values`: the acts and the names are the operands', each typed by the
  source and none a borrow.
- `edge`, `placed`, `valid`: the arrival is on the edge, with the bindings where the row has them. -/
structure OperandWalk (T : EdgeTyping R src f fn W) (plain : reach.redirect = [])
    (V : ViewArrivals W f.readAct reach (operandRow R src f rd.names fuel ns) b.store Valid) (q : SPos)
    (written : Tree → Tree) (ps : List (List (Act (R.setting src)) × String)) (later : List (Act (R.setting src)))
    (st : State (R.setting src)) (held : SValuation → Prop) : Prop where
  given : EdgePremises W (viewWalking T plain V) fn rd q written
  atoms : ∀ n, AtomsTo (viewWalking T plain V) fn rd q written n
  made : ∃ depth, DescribeProof.PartsOf rd depth ns ps
  typed : ∀ n ∈ ns, n.prod = "atom" ∧ (q, written (atomExpr n)) ∈ typedExprs fn
  origins : ∀ n ∈ ns, RowOrigin R src f fn rd q written n
  values : ∀ n ∈ ns, borrowedOutright (atomExpr n) = none
  edge : W.At (ps.flatMap (·.1) ++ later) st b held
  placed : NamesPlaced rd.names f.readAct st b held
  valid : Valid [] st b

variable {T : EdgeTyping R src f fn W} {plain : reach.redirect = []}
  {V : ViewArrivals W f.readAct reach (operandRow R src f rd.names fuel ns) b.store Valid}

namespace OperandWalk

/-- Where the source's operands come to their values, so do the acts: the
arrival they lead to has the row's store, and each name holds its value. -/
theorem holds (H : OperandWalk T plain V q written ps later st held) {t : Store} {events : List RowEvent}
    {hs : List Held}
    (ran : execRow reach (operandRow R src f rd.names fuel ns) b.store [] = .ok t events (.goto hs)) :
    ∃ c out, ActsTaken (R.setting src) st (ps.flatMap (·.1)) b c held out ∧ c.store = t ∧
      W.At later (st.applyAll (ps.flatMap (·.1))) c out ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll (ps.flatMap (·.1))) c v →
        OperandsStand rd (st.applyAll (ps.flatMap (·.1))) v ns (ps.map (·.2)) hs := by
  obtain ⟨_, made⟩ := H.made
  have evaluated := operands_evaluated H.given H.atoms made H.typed H.origins H.values
    (k := fun hs => .finish (.goto hs)) (fuel := fuel) H.edge H.placed ⟨.entry, H.valid⟩
  cases evaluated with
  | gives seen x y c out walk taken _ value _ _ =>
    have same : RowResult.ok c.store ([] ++ seen) (.goto x) = .ok t events (.goto hs) :=
      (walk (fun hs => .finish (.goto hs)) []).symm.trans ran
    cases same
    exact ⟨c, out, taken, rfl, H.edge.after T made.rowFree taken, value⟩
  | stops why walk _ =>
    have same : RowResult.stuck why = .ok t events (.goto hs) :=
      (walk (fun hs => .finish (.goto hs)) []).symm.trans ran
    cases same

/-- Where they stop for a reason of an operation's, one of the acts is
undefined at a cut the run reaches. -/
theorem stops (H : OperandWalk T plain V q written ps later st held) {why : String}
    (owner : stuckOwner why = some .operations)
    (ran : execRow reach (operandRow R src f rd.names fuel ns) b.store [] = .stuck why) :
    ∃ pre rest act post c out, ps.flatMap (·.1) = pre ++ rest ++ act :: post ∧
      ActsTaken (R.setting src) st pre b c held out ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) c v →
        UndefinedBefore (R.setting src) (st.applyAll pre) v pre rest act := by
  obtain ⟨_, made⟩ := H.made
  have evaluated := operands_evaluated H.given H.atoms made H.typed H.origins H.values
    (k := fun hs => .finish (.goto hs)) (fuel := fuel) H.edge H.placed ⟨.entry, H.valid⟩
  cases evaluated with
  | gives seen x y c out walk _ _ _ _ _ =>
    have same : RowResult.ok c.store ([] ++ seen) (.goto x) = .stuck why :=
      (walk (fun hs => .finish (.goto hs)) []).symm.trans ran
    cases same
  | stops found walk undefined =>
    have same : RowResult.stuck found = .stuck (P := List Held) why :=
      (walk (fun hs => .finish (.goto hs)) []).symm.trans ran
    cases same
    rcases undefined owner with here | ⟨_, _, _, _, _, _, some_, _⟩
    · exact here
    · exact absurd rfl some_

variable {own : ActId} {w : MemberAt} {s t : Store} {events : List RowEvent}

/-- The values a member's executed row read are those the operands' names hold. -/
theorem member (H : OperandWalk T plain V q written ps later st held) (base : f.readAct = w.base)
    (store : b.store = s.renamed (w.exchange own)) (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (names : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    {hs : List Held} {ws : List Owned} (owned : ownedAll hs = some ws)
    (path : RowPrefix reach (MemberEntry.argumentHomes w own (withAtoms (R.params src) (R.source src) own rd.names
      fuel ns fun xs => .finish (.goto xs))) s (.finish (.goto hs)) t events) :
    ∃ c out, ActsTaken (R.setting src) st (ps.flatMap (·.1)) b c held out ∧
      NamedAs (w.exchange own) (MemberAt.Sound (w.exchange own) (w.inBase own)) t c.store ∧
      W.At later (st.applyAll (ps.flatMap (·.1))) c out ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll (ps.flatMap (·.1))) c v →
        ∀ x u, (x, u) ∈ (ps.map (·.2)).zip ws →
          OperandHolds (R.setting src) (st.applyAll (ps.flatMap (·.1))) v x (.owned u) := by
  obtain ⟨u, ran, stores⟩ := viewedValues plain acts names path
  rw [← base, ← store] at ran
  obtain ⟨c, out, taken, rfl, on, stand⟩ := H.holds ran
  exact ⟨c, out, taken, stores, on, fun v holds covers =>
    ((stand v holds covers).owned ((RowsAlong.ownedAll_renamed hs).trans owned)).2.1⟩

theorem memberStops (H : OperandWalk T plain V q written ps later st held) (base : f.readAct = w.base)
    (store : b.store = s.renamed (w.exchange own)) (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (names : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    {why : String} (owner : stuckOwner why = some .operations)
    (path : RowPrefix reach (MemberEntry.argumentHomes w own (withAtoms (R.params src) (R.source src) own rd.names
      fuel ns fun xs => .finish (.goto xs))) s (.outside why) t events) :
    ∃ pre rest act post c out, ps.flatMap (·.1) = pre ++ rest ++ act :: post ∧
      ActsTaken (R.setting src) st pre b c held out ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) c v →
        UndefinedBefore (R.setting src) (st.applyAll pre) v pre rest act := by
  have ran := viewedStop plain acts names path
  rw [← base, ← store] at ran
  exact H.stops owner ran

end OperandWalk

end Walk

end Kernel.FirstRowView

#print axioms Kernel.FirstRowView.viewedArguments
#print axioms Kernel.FirstRowView.viewPremises
#print axioms Kernel.FirstRowView.OperandWalk.member
#print axioms Kernel.FirstRowView.OperandWalk.memberStops
