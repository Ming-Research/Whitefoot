module

public import Whitefoot.SafetyProof.HostSourceRow
public import Whitefoot.SafetyProof.HostReplay
public import Whitefoot.GuardProgress
public import Whitefoot.SourceRowsProof

/-! # The host call of a row of the code [GRAM-13, PAR-1]

The code has rows of its own at an overlap site, and runs the row of the
source elsewhere. A member runs the source's row at the same position with
the names of outer bindings moved. Only such a row calls the host. -/

@[expose] public section

namespace Kernel.MemberEntry

open DescribeProof

section Marking

variable (c : SiteCode)

/-- Marking a cell changes what an assignment displaces, which no call reads. -/
theorem marking_instance (caller : String) (marked : Option String) (e : Tree) :
    instanceOf? c.marking.base.params c.base.source caller marked e =
      instanceOf? c.base.params c.base.source caller marked e := rfl

theorem marking_expression (f : SourceFn) (pt : SourcePt) :
    expressionAt c.marking.base.params c.base.source f pt = expressionAt c.base.params c.base.source f pt := rfl

theorem marking_atoms (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    @withAtoms SourcePt c.marking.base.params c.base.source act scope fuel =
      @withAtoms SourcePt c.base.params c.base.source act scope fuel := by
  have one := (RowProgress.marked (Q := SourcePt) c act scope fuel).1
  funext args k
  induction args generalizing k with
  | nil => rfl
  | cons _ _ ih => simp only [withAtoms, one, ih]

theorem marking_targetRow (act : ActId) (scope : List (String × String)) (fuel : Nat) (t : CallTarget)
    (as : List Tree) (dest : Place) (resume : Option SourcePt) :
    targetRow (fun q _ => q) c.marking.base.params c.base.source act scope fuel t as dest resume =
      targetRow (fun q _ => q) c.base.params c.base.source act scope fuel t as dest resume := by
  unfold targetRow
  rw [marking_atoms]

theorem marking_updateRow (act : ActId) (scope : List (String × String)) (fuel : Nat) (u : TargetUpdate)
    (resume : Option SourcePt) :
    targetUpdateRow (fun q _ => q) c.marking.base.params c.base.source act scope fuel u resume =
      targetUpdateRow (fun q _ => q) c.base.params c.base.source act scope fuel u resume := by
  unfold targetUpdateRow takeUpdated
  rw [marking_atoms, (RowProgress.marked (Q := SourcePt) c act scope fuel).2.2.1]

theorem HostEnters.unmarked {act : ActId} {caller : String}
    {evaluates : Tree → List (String × String) → Nat → Prop} {updates : Tree → Prop} {row : Row SourcePt}
    (enters : HostEnters c.marking.base.params c.base.source act caller evaluates updates row) :
    HostEnters c.base.params c.base.source act caller evaluates updates row := by
  cases enters with
  | apart none => exact .apart none
  | target at_ found =>
    rw [marking_targetRow]
    exact .target at_ (by rw [← marking_instance]; exact found)
  | update at_ of_ updated found =>
    rw [marking_updateRow]
    exact .update at_ of_ updated (by rw [← marking_instance]; exact found)

end Marking

section Ran

variable {r : StrandReach} {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId}

/-- An execution that ends in a host call evaluated the operands of the call
the reader selects, or those after the target of an in-place update. -/
theorem HostEnters.ran {caller : String} {evaluates : Tree → List (String × String) → Nat → Prop}
    {updates : Tree → Prop} {row : Row SourcePt} (enters : HostEnters prm src act caller evaluates updates row) {s after : Store}
    {acc evs : List RowEvent} {c : Control SourcePt} (out : CallsOut c)
    (ran : execRow r (asRun pt act row) s acc = .ok after evs c) :
    (∃ e scope fuel t as dest resume, evaluates e scope fuel ∧ instanceOf? prm src caller none e = some (t, as) ∧
      execRow r (asRun pt act (withAtoms prm src act scope fuel as fun hs =>
        enterTarget (fun q _ => q) t hs dest resume)) s acc = .ok after evs c) ∨
    ∃ s' e scope fuel u a resume, evaluates e scope fuel ∧ updates s' ∧ targetUpdateOf? prm src caller s' = some u ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧
      execRow r (asRun pt act (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume)) s acc =
        .ok after evs c := by
  cases enters with
  | apart none =>
    exfalso
    have moved : RowFinishes (fun c => ¬ CallsOut c) (asRun pt act row) := by
      unfold asRun
      split
      · refine MemberAt.row_finishes _ act ?_ none
        intro c quiet
        cases c <;> first | exact quiet | exact id
      · exact none
    exact own_execRow_finishes _ moved ran out
  | target at_ found => exact .inl ⟨_, _, _, _, _, _, _, at_, found, ran⟩
  | update at_ of_ updated found => exact .inr ⟨_, _, _, _, _, _, _, at_, of_, updated, found, ran⟩

end Ran

variable {c : SiteCode} {pt : SourcePt} {act : ActId}

/-- What the reader selects at the point. -/
def EvaluatedAt (c : SiteCode) (pt : SourcePt) (e : Tree) (scope : List (String × String)) (fuel : Nat) : Prop :=
  ∃ f, c.base.source.fn? pt.fn = some f ∧
    expressionAt c.base.params c.base.source f pt = some (e, scope, fuel)

/-- A statement the rows of the point are of. -/
def OfPoint (c : SiteCode) (pt : SourcePt) (s : Tree) : Prop :=
  ∃ f, c.base.source.fn? pt.fn = some f ∧ RowStatement f pt s

/-- Each binding statement a row of the point runs has one right side. -/
def OneSides (c : SiteCode) (pt : SourcePt) : Prop :=
  ∀ f pi, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
    OneSide pi.stmt ∧ ∀ m, partMove? pi.scope pi.stmt = some m → OneSide m.stmt

/-- The source's row at a point of no member, under the code's parameters or
those it is marked with. -/
private theorem source_enters {prm : RowParams} {q : SourcePt} (one : OneSides c q)
    (same : ∀ f e scope fuel, expressionAt prm c.base.source f q = some (e, scope, fuel) →
      expressionAt c.base.params c.base.source f q = some (e, scope, fuel)) :
    HostEnters prm c.base.source act q.fn (EvaluatedAt c q) (OfPoint c q) (sourceRowOf prm c.base.source posInfo q act) := by
  cases role : q.caller with
  | some r =>
    refine .apart ?_
    simp only [sourceRowOf, sourceRowWith, role]
    exact .outside _
  | none =>
    cases fn : c.base.source.fn? q.fn with
    | none =>
      refine .apart ?_
      simp only [sourceRowOf, sourceRowWith, role, fn]
      exact .outside _
    | some f =>
      exact (sourceRow_hosts fn role (fun pi here => (one f pi fn here).1)
        (fun pi m here moves => (one f pi fn here).2 m moves)).mono
          (fun e scope fuel found => ⟨f, fn, same f e scope fuel found⟩) fun s found => ⟨f, fn, found⟩

private theorem plain_enters {d : SiteCode} {q : SourcePt} (source : d.base.source = c.base.source)
    (row : HostEnters d.base.params c.base.source act q.fn (EvaluatedAt c q) (OfPoint c q)
      (sourceRowOf d.base.params c.base.source posInfo q act)) :
    HostEnters d.base.params c.base.source act q.fn (EvaluatedAt c q) (OfPoint c q) (d.plainRow q act) := by
  rw [← source] at row ⊢
  have goes : ∀ p : SourcePt, ¬ CallsOut (.goto p) := fun _ => id
  unfold SiteCode.plainRow
  split
  · exact row
  · split
    · exact .apart (loopHeaderRow_finishes goes _ _ _)
    · split
      · exact .apart (loopEndRow_finishes goes _ _ _)
      · split
        · exact .apart (edge_finishes goes fun _ _ _ _ => id)
        · exact row

/-- A row of the code that calls the host is the row that evaluates the
operands of the call the reader selects, as the strand at the point runs it. -/
theorem code_enters (one : OneSides c pt) :
    RowFinishes (fun ctl => ¬ CallsOut ctl) (Code.rowAt c pt act) ∨
      ∃ row, Code.rowAt c pt act = asRun pt act row ∧
        HostEnters c.base.params c.base.source act pt.fn (EvaluatedAt c pt) (OfPoint c pt) row := by
  have source := source_enters (act := act) (prm := c.base.params) one fun _ _ _ _ h => h
  have bare : pt.caller = none → ∀ row, asRun pt act row = row := fun role row => by
    unfold asRun
    rw [role]
  refine SiteCode.rowAt_cases c pt act
    (K := fun row => RowFinishes (fun ctl => ¬ CallsOut ctl) row ∨
      ∃ row₀, row = asRun pt act row₀ ∧
        HostEnters c.base.params c.base.source act pt.fn (EvaluatedAt c pt) (OfPoint c pt) row₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s _
    refine .inl ?_
    unfold siteRow
    dsimp only
    repeat' first
      | exact .outside _
      | exact .finish _ id
      | exact readRefs_finishes _ (fun _ => .finish _ id) _ _
      | split
  · cases role : pt.caller with
    | none => exact .inr ⟨_, (bare role _).symm, source⟩
    | some r =>
      refine .inl ?_
      simp only [sourceRowOf, sourceRowWith, role]
      exact .outside _
  · intro role
    exact .inr ⟨_, (bare role _).symm, plain_enters rfl source⟩
  · exact .inl (.finish _ id)
  · intro w
    exact .inl (w.handBack_finishes act id)
  · intro a _ _ _
    exact .inl (memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => id)
  · intro w role _
    refine .inr ⟨c.marking.plainRow { pt with caller := none } act, ?_, ?_⟩
    · unfold asRun
      rw [role]
    · have inner : HostEnters c.marking.base.params c.base.source act pt.fn (EvaluatedAt c { pt with caller := none }) (OfPoint c { pt with caller := none })
          (sourceRowOf c.marking.base.params c.base.source posInfo { pt with caller := none } act) :=
        source_enters (c := c) (q := { pt with caller := none }) one fun _ _ _ _ h => h
      exact (plain_enters (c := c) (d := c.marking) (q := { pt with caller := none }) rfl inner).unmarked

/-- Where a row of the code calls the host, the reader's call at the point is
the one that ran, and the reader finds again each of its operands that no
operand takes from. An in-place update takes its first operand before the
others (`HostEnters.ran`). -/
theorem code_operands {reach : StrandReach} (straight : reach.redirect = []) (one : OneSides c pt)
    {s after : Store} {evs : List RowEvent} {ctl : Control SourcePt} (out : CallsOut ctl)
    (ran : execRow reach (Code.rowAt c pt act) s [] = .ok after evs ctl) :
    (∃ e scope fuel t as hs args dest resume, EvaluatedAt c pt e scope fuel ∧
      instanceOf? c.base.params c.base.source pt.fn none e = some (t, as) ∧ hs.length = as.length ∧
      passArgs t.params hs = .ok args ∧
      execRow reach (asRun pt act (enterTarget (fun q _ => q) t hs dest resume)) after evs = .ok after evs ctl ∧
      ∀ (i : Nat) a h p, as[i]? = some a → hs[i]? = some h → t.params[i]? = some p →
        ∀ R : Place → Prop, AtomTouches c.base.params c.base.source act scope fuel R (fun _ => False) a →
        (∀ b ∈ as, ∃ R' C, AtomTouches c.base.params c.base.source act scope fuel R' C b ∧
          ∀ q q', R q → C q' → (placeAs pt act q').overlaps (placeAs pt act q) = false) →
        readHostAtom c.base.params c.base.source pt act scope fuel after p a = some (heldAs pt act h)) ∨
    ∃ s' e scope fuel u a resume, EvaluatedAt c pt e scope fuel ∧ OfPoint c pt s' ∧
      targetUpdateOf? c.base.params c.base.source pt.fn s' = some u ∧
      instanceOf? c.base.params c.base.source pt.fn none e = some (u.target, a :: u.rest) ∧
      execRow reach (asRun pt act (targetUpdateRow (fun q _ => q) c.base.params c.base.source act scope fuel u resume))
        s [] = .ok after evs ctl := by
  rcases code_enters (act := act) one with silent | ⟨row, eq, enters⟩
  · exact absurd out (own_execRow_finishes _ silent ran)
  · rw [eq] at ran
    rcases enters.ran out ran with ⟨e, scope, fuel, t, as, dest, resume, at_, found, ran⟩ | update
    · obtain ⟨hs, args, len, pass, done, each⟩ := operands_kept straight ran
      exact .inl ⟨e, scope, fuel, t, as, hs, args, dest, resume, at_, found, len, pass, done, each⟩
    · exact .inr update

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.code_operands
