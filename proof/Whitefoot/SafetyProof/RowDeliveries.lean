module

public import Whitefoot.ConcurrencyProof.CopiesUnnamed
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.Determinism
public import Whitefoot.EntryHandleTypes
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.MemberConclusions
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.SourceCopies

/-! # Deliveries before a row-locality proof

Only the machine before a delivery needs the ownership realization.
A waiting outcome is checked on its production edge, even if the
destination machine is the last machine of the execution.
-/

@[expose] public section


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

/-- Serial members can change the control seen by ownership on calls
and launches. Neither change supplies a value. For a delivery use the
actual frame's origin and the activation in which the node is read. -/
theorem orderedDelivery [PointReading P] {R : Realized C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {es : List RowEvent} {ctl : Control P}
    (agree : HandleTypeAgreement R.tc table number valid decision)
    (typed : callsTyped R.tc R.prog = true)
    (rows : RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (values : HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (run : OrderedFrame R.code R.env m s st f) (live : st.completed = false)
    (row : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es ctl) :
    HostCalls.supplied R.env m f.origin ctl ∧ ctl.receivesValue R.env m f.origin = true := by
  obtain ⟨rest, stack⟩ := run.1.2.2.2.2.2
  rcases (rows.1 run.2 s st f rest run.1 stack).2 with
    ⟨fn, j, point, check, _⟩ | ⟨below, tail, _, ends⟩
  · rw [row] at check
    obtain ⟨cx, a, node, atNode⟩ := InOrder.reads_node check
    unfold frameRealizes frameRealizesAt at check
    rw [atNode, Option.any_some] at check
    obtain ⟨seen, saw, ok⟩ := HostCalls.option_any check
    change (MemberControl.read store cx.body fn R.nodeOf f rest (m.counts f.origin).started
      node ctl).map (RowResult.ok store es) = some seen at saw
    by_cases same : seen = .ok store es ctl
    · subst seen
      have hz : stepRealizes R.tc (R.val m f) R.prog R.nodeOf R.pr fn j m.store f.readAct
          (rowStoreBefore R.code m st f) (readFrames R.nodeOf (f :: rest)) (.ok store es ctl) = true := by
        unfold stepRealizes
        rw [atNode]
        exact ok
      obtain ⟨b, body, _, found, rfl⟩ := nodeAt?_some atNode
      have fit := values s st f store es ctl fn j b node run live row point body found
      simp only [stepRealizesAt, Bool.and_eq_true] at ok
      have given := HostCalls.supplied_of_fit (f := { f with act := f.readAct })
        (Bool.and_eq_true_iff.mp ok.1.1).2
        (stepLeaves_parts ok.1.2).callArgsMatch fit
      refine ⟨given, receives given ?_⟩
      rintro walk value dest next rfl
      exact wordInitial agree typed hz
    · cases ctl <;> first | exact ⟨trivial, rfl⟩ | skip
      all_goals
        by_cases own : f.readAct = f.act
        · simp [MemberControl.read, own] at saw
          exact (same saw.symm).elim
        · simp [MemberControl.read, own] at saw
  · rw [(MemberControl.handover ends).1] at row
    simp only [execRow, RowResult.ok.injEq] at row
    rw [← row.2.2]
    exact ⟨trivial, rfl⟩

open InOrder InOrder.Numbering in
/-- Use the serial execution through production's predecessor. The
projected strand still has the original call index and origin. -/
private theorem orderedWaiting [PointReading P] {R : Realized C P Ty} {m : Machine P}
    {st : Strand P} {k : Nat} {dest : Place} {writes : List Place} {next : P}
    (reach : Reaches R.code R.env (Machine.start R.code) m) (limit : NoneTaken m)
    (real : RealizesOn (UpTo R.code R.env m) (Crossed R.code R.env m)
      R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (found : m.strand? st.id = some st) (waits : st.mode = .host k dest writes next none) :
    R.env.inputs.hostValues st.origin k writes = true := by
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  have h : Ordered R sizes m :=
    ordered_of_read path limit (relation_parts real).1 (relation_parts real).2.1
  have checked := h.realizes real (h.captures (relation_parts real).2.2)
  have look : (InOrder.project (ofExtra sizes) R.nodeOf m).strand? st.id =
      some (strand Point.own (stack R.nodeOf) (boundary sizes) st) := by
    unfold InOrder.project
    rw [InOrder.lookup, found]
    rfl
  have md : (strand Point.own (stack R.nodeOf) (boundary sizes) st).mode =
      .host k dest writes (.own next) none := by
    change mode Point.own st.mode = _
    rw [waits]
    rfl
  have given := (HostCalls.supplied_waiting checked h.here (List.mem_of_find?_eq_some look)
    md (fun _ _ => trivial)).1
  have origin : (strand Point.own (stack R.nodeOf) (boundary sizes) st).origin = st.origin :=
    strand_origin (ofExtra sizes) R.nodeOf st
  rw [origin] at given
  exact given

/-- Delivery evidence for a cut up to and including a first launch
taking permission. Only the sources must still be serial. -/
theorem serialDeliveries [PointReading P] {R : Realized C P Ty}
    (agree : HandleTypeAgreement R.tc table number valid decision)
    (past : PrefixInduction.Before R.code R.env (fun u => NoneTaken u ∧
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u)
        R.code R.env R.tc R.pr R.prog R.nodeOf R.val) z) :
    CopiesUnnamed.Deliveries R.code R.env z := by
  constructor
  · intro u st f rest store es ctl taken mem mode pending frames row
    obtain ⟨reach, v, step, suffix⟩ := taken
    have move : stepAt R.code R.env u (.strand st.id) = some v := step
    obtain ⟨limit, real⟩ := past u v _ reach move suffix
    have look := strand?_of_nodup (strandIds_nodup reach) mem
    have live : st.completed = false := by
      apply Bool.eq_false_iff.mpr
      intro done
      rw [stepBy_completed R.code R.env u st.id ⟨st, look, done⟩] at step
      cases step
    have run : OrderedFrame R.code R.env u st.id st f :=
      ⟨⟨reach, running_of_stepAt move, look, pending, mode, rest, frames⟩, limit⟩
    obtain ⟨_, _, _, typed, _, _, _, _, _, _, _, rows, ⟨_, values⟩, _⟩ := real
    have here : UpTo R.code R.env u u := .inr ⟨trivial, rfl⟩
    exact (orderedDelivery (R := R) agree typed (rows u here) (values u here) run live row).2
  · intro u v st k dest writes next reach move suffix look mode
    obtain ⟨limit, real⟩ := past u v _ reach move suffix
    exact orderedWaiting (R := R) reach limit real look mode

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

/-- Copy separation at a serial endpoint uses no realization at
the endpoint and no assumption about the endpoint trace. -/
theorem serialCopies {R : Realized (Started SiteCode) SourcePt Ty} {m : Machine SourcePt}
    (names : ReaderNames R.code.code.base.params R.code.code.base.source)
    (caller : R.code.start.CallerPlain)
    (agree : HandleTypeAgreement R.tc table number valid decision)
    (limit : NoneTaken m)
    (past : PrefixInduction.Before R.code R.env (fun u =>
      RealizesOn (UpTo R.code R.env u) (Crossed R.code R.env u)
        R.code R.env R.tc R.pr R.prog R.nodeOf R.val) m) :
    CopiesUnnamedIn R.code R.env m := by
  apply siteCode_copies_of_deliveries (c := R.code) names caller
  apply serialDeliveries (R := R) agree
  intro u v src reach step suffix
  exact ⟨limit.before reach (.step _ _ _ src step suffix), past u v src reach step suffix⟩

/-- Obtain copy separation at the chosen endpoint before supplying
the frozen sources or the coverage of any member there. -/
theorem copiesBeforeLocality {R : SeqRun (Started SiteCode) SourcePt Ty} {m : Machine SourcePt}
    (names : ReaderNames R.code.code.base.params R.code.code.base.source)
    (caller : R.code.start.CallerPlain) (past : RealizedBefore R m)
    (agree : HandleTypeAgreement R.tc table number valid decision) : CopiesUnnamedIn R.code R.env m :=
  siteCode_copies_of_deliveries (c := R.code) names caller (deliveries past agree)

end Kernel.RowPlaces
