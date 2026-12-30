import Whitefoot.ConcurrencyProof.CopiesUnnamed
import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.Determinism
import Whitefoot.EntryHandleTypes
import Whitefoot.OwnProofs.HostCalls
import Whitefoot.OwnProofs.WholeRuns
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.SourceCopies

/-! # Deliveries before a row-locality proof

Only the machine before a delivery needs the ownership realization.
A waiting outcome is checked on its production edge, even if the
destination machine is the last machine of the execution.
-/

namespace Kernel.RowPlaces

open ReadyArrivalsProof

variable {C P Ty : Type} [Code C P] {env : Env} {z : Machine P}

omit [Code C P] in
private theorem receives {u : Machine P} {origin : StrandId} {ctl : Control P}
    (values : HostCalls.supplied env u origin ctl)
    (word : ∀ walk value dest next, ctl = .create .word walk value dest next →
      value.handles.isEmpty = true) : ctl.receivesValue env u origin = true := by
  cases ctl with
  | input =>
    unfold HostCalls.supplied at values
    simp only [Control.receivesValue, values, Option.isNone_none]
  | host _ _ waits _ _ _ =>
    cases waits with
    | false => exact values
    | true => rfl
  | create kind walk value dest next =>
    cases kind with
    | word => exact word walk value dest next rfl
    | _ => rfl
  | _ => rfl

variable [DecidableEq Ty]

/-- The ownership run at a strict predecessor must cover its own earlier
host calls. No realization at the destination is used. -/
def RealizedBefore (R : SeqRun C P Ty) (z : Machine P) : Prop :=
  PrefixInduction.Before R.code R.env
    (fun u => R.At u ∧ R.RealizesOn (R.UpTo u) (R.Crossed u)) z

/-- For a program without member launches, use the actual steps as
the ownership run. Even the final edge needs only the realization
through its source. A serial choice at a site does not by itself give
MemberFree. -/
theorem realizedBefore_of_memberFree [PointReading P] {R : Realized C P Ty}
    (free : R.MemberFree)
    (past : PrefixInduction.Before R.code R.env (fun u =>
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u)
        R.code R.env R.tc R.pr R.prog R.nodeOf R.val) z) :
    RealizedBefore R.run z := by
  intro u v src reach step suffix
  have real := Realized.run_realizesOn free (past u v src reach step suffix)
  exact ⟨Realized.run_at.mpr reach, real.mono (fun _ => Realized.run_passedBy.mp)
    (fun _ _ _ => Realized.run_crossed.mp)⟩

variable {table : TypeTable} {number : Ty → Nat} {valid : Ty → Prop} {decision : Ty}

omit [Code C P] in
/-- The control identifies the object kind and checks the initial
value. The last sharing event identifies the content type of that
same declaration [SHARE-3]. -/
private theorem wordInitial {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {nodes : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat}
    {val : Valuation} {initial store : Store} {before : Nat → Option Store}
    {act : ActId} {frames : List (Frame P)} {es : List RowEvent}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : P}
    (agree : HandleTypeAgreement tc table number valid decision)
    (typedCalls : callsTyped tc prog = true)
    (hz : stepRealizes tc val prog nodes pr fn j initial act before frames
      (.ok store es (.create .word walk value dest next)) = true) : value.handles.isEmpty = true := by
  obtain ⟨cx, a, node, atNode, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, _, found, rfl⟩ := nodeAt?_some atNode
  have ctl := (Bool.and_eq_true_iff.mp acts).2
  unfold controlMatches at ctl
  generalize nodeReleases _ a node.evs = pair at ctl
  obtain ⟨rels, ends⟩ := pair
  have creation := (Bool.and_eq_true_iff.mp ctl).2
  split at creation
  · rename_i x src t lastEvent
    simp only [Bool.and_eq_true, beq_iff_eq] at creation
    obtain ⟨⟨tx, mode⟩, named, kind⟩ := HostCalls.option_any creation.1.1.1.1
    obtain ⟨⟨k, content⟩, obj, isWord⟩ := HostCalls.option_any kind
    change b.decl? x = some (tx, mode) at named
    change tc.object tx = some (k, content) at obj
    have same : k = .word := beq_iff_eq.mp isWord
    subst k
    have typed := (callsTyped_at typedCalls body (List.mem_of_getElem? found)
      (Ev.mem_of_getLast? lastEvent)).1
    simp only [evTyped, named, obj, Option.map_some, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq] at typed
    have fit : fitsTy tc t value = true := creation.1.1.2
    have contentType : content = t := typed.2.1
    rw [← contentType, agree.word _ _ obj] at fit
    rw [HandleOrigin.decision_empty agree fit]
    rfl
  · contradiction

theorem deliveries {R : SeqRun C P Ty} (past : RealizedBefore R z)
    (agree : HandleTypeAgreement R.tc table number valid decision) : CopiesUnnamed.Deliveries R.code R.env z := by
  constructor
  · intro u st f callers store es ctl taken mem mode pending frames row
    obtain ⟨reach, v, step, rest⟩ := taken
    have move : stepAt R.code R.env u (.strand st.id) = some v := step
    obtain ⟨here, real⟩ := past u v _ reach move rest
    have look := strand?_of_nodup (strandIds_nodup reach) mem
    have live : st.completed = false := by
      apply Bool.eq_false_iff.mpr
      intro done
      have no := stepBy_completed R.code R.env u st.id ⟨st, look, done⟩
      rw [no] at step
      cases step
    have running : R.Running u st.id st f :=
      ⟨⟨here, here.busy_row row, here.calm (stepAt_unexhausted move)⟩, running_of_stepAt move,
        look, pending, mode, callers, frames⟩
    refine receives (HostCalls.supplied_at real running live row (fun _ => .inr ⟨trivial, rfl⟩)) ?_
    rintro walk value dest next rfl
    obtain ⟨fn, j, _, hz⟩ := realizes_at real running (fun _ => .inr ⟨trivial, rfl⟩)
    rw [row] at hz
    exact wordInitial agree real.2.2.2.1 hz
  · intro u v st k dest writes next reach move rest look mode
    obtain ⟨here, real⟩ := past u v _ reach move rest
    exact (HostCalls.supplied_waiting real here (List.mem_of_find?_eq_some look) mode
      (fun _ earlier => .inl earlier)).1

/-- Obtain copy separation at the chosen endpoint before supplying
the frozen sources or the coverage of any member there. -/
theorem copiesBeforeLocality {R : SeqRun (Started SiteCode) SourcePt Ty} {m : Machine SourcePt}
    (names : ReaderNames R.code.code.base.params R.code.code.base.source)
    (caller : R.code.start.CallerPlain) (past : RealizedBefore R m)
    (agree : HandleTypeAgreement R.tc table number valid decision) : CopiesUnnamedIn R.code R.env m :=
  siteCode_copies_of_deliveries (c := R.code) names caller (deliveries past agree)

end Kernel.RowPlaces
