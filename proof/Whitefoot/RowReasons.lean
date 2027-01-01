module

public import Whitefoot.MemberRowsProof
public import Whitefoot.RowReasons.Rows
public import Whitefoot.RowReasons.Sites

/-!
# The reasons and the points a source's rows give

Chapter 12's reasons for a stuck strand are listed in `contextTexts`.
The shape of the code and the exclusion of waiting members rule out
`codeStops`. The other reasons concern starts and their joins, atomic
statements, guards and the reduction of accumulated cells at a site's join
(`joinStops`, `statementStops`, `guardStops`, `reduceStops`).

Each reason a row gives has an owner and lies outside `contextTexts`
(`RowFine`), where the row's
statement stands as an accepted source's does (`RowStands`), given that a
reader's operation table, name resolution and forwarding outcome give no
reason of chapter 12 and none without an owner, and that its instances are as
their declarations say (`ReaderTexts`); and each point a row goes on at is of
the source, of a member of a site, or the launch of one (`SiteCode.Placed`).
`ConcurrencyProof/SourceStops.lean` carries both along an execution.
-/

@[expose] public section


namespace Kernel

namespace RowReasons

variable {c : SiteCode}

/-- The row at a point of the source goes on at points of the source, or, from
the header of a counted loop that is a site, at the launch of its range. -/
theorem plainRow_settles {G : SourcePt → Prop} (texts : ReaderTexts c.base.params c.base.source) {pt : SourcePt}
    (to : ∀ q : SourcePt, q.caller = none → G q)
    (launch : c.isLoop pt.fn pt.pos = true → ∀ phase range refs,
      G { fn := pt.fn, pos := pt.pos, phase, caller := some (.launch (some range) refs none) })
    (plain : pt.caller = none)
    (stands : ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source f pt s) (act : ActId) :
    RowEnds (Control.Settled G) RowFine (c.plainRow pt act) := by
  have source : RowEnds (Control.Settled G) RowFine
      (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    sourceRowWith_ends (mk := fun q _ => q) texts (fun q _ none => to q none) posInfo plain (stands _ _ _) act
  unfold SiteCode.plainRow
  split
  · exact source
  · split
    · rename_i loop
      have loop := (Bool.and_eq_true_iff.mp loop).2
      unfold loopHeaderRow
      split
      · exact .outside _ (by decide +kernel)
      · refine .read _ _ fun _ => .read _ _ fun _ => ?_
        split
        · split
          · exact readRefs_ends _ (fun _ => .finish _ (launch loop _ _ _)) _ _
          · exact .finish _ (to _ plain)
        · exact .outside _ (by decide +kernel)
    · split
      · unfold loopEndRow
        split
        · exact .outside _ (by decide +kernel)
        · refine .read _ _ fun _ => ?_
          split
          · exact .write _ _ _ (.finish _ (to _ plain))
          · exact .outside _ (by decide +kernel)
      · split
        · exact ends_edge (mk := fun q _ => q) fun q _ none => to q none
        · exact source

theorem plainRow_ends (texts : ReaderTexts c.base.params c.base.source) {pt : SourcePt}
    (plain : pt.caller = none)
    (stands : ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source f pt s) (act : ActId) :
    RowEnds (Control.Settled (Bare c)) RowFine (c.plainRow pt act) :=
  plainRow_settles texts (fun _ none => .inl none)
    (fun loop _ _ _ => .inr ⟨_, _, rfl, isLoop_site loop _ _ _ _⟩) plain stands act

private theorem memberCallRow_ends {pt : SourcePt} (held : c.callHeld pt.fn pt.pos = true) (caller : ActId) :
    RowEnds (Control.Settled c.Placed) RowFine (memberCallRow c.base.params c.base.source pt caller) := by
  have whole := held
  unfold SiteCode.callHeld at held
  have held := (Bool.and_eq_true_iff.mp held).2
  cases info : (c.base.source.fn? pt.fn).bind fun f => posInfo f pt.pos with
  | none =>
    rw [info] at held
    cases held
  | some pi =>
  have held : (callStatement c.base.params c.base.source pi.stmt && (partMove? pi.scope pi.stmt).isNone) = true := by
    rw [info] at held
    exact held
  obtain ⟨statement, moves⟩ := Bool.and_eq_true_iff.mp held
  have moves : partMove? pi.scope pi.stmt = none := by simpa using moves
  unfold callStatement at statement
  obtain ⟨kind, called⟩ := Bool.and_eq_true_iff.mp statement
  obtain ⟨⟨g, args⟩, call⟩ := Option.isSome_iff_exists.mp called
  simp only [memberCallRow, info, kind, moves, call, ↓reduceIte]
  refine ends_callRow (mk := fun q _ => q) (fun q _ none => placed_source none) ?_
  intro r resumed
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
  exact ⟨.inr (memberReturn_returns ..), whole⟩

end RowReasons

open RowReasons in
/-- Each row of a source's code, at a point an execution reaches, gives only
reasons with an owner that the code does not exclude, and goes on at such
points. -/
theorem SiteCode.rowAt_ends {c : SiteCode} (formed : SitesFormed c)
    (texts : ReaderTexts c.base.params c.base.source) {pt : SourcePt} (placed : c.Placed pt)
    (stands : (pt.caller = none ∨ (∃ w, pt.caller = some (.member w)) ∧ pt.phase ≠ memberReturnPhase) →
      ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
        (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
          RowStands c.base.params c.base.source f { pt with caller := none } s) (act : ActId) :
    RowEnds (Control.Settled c.Placed) RowFine (Code.rowAt c pt act) := by
  have bare : ∀ ctl : Control SourcePt, (ctl.Settled (Bare c)) → ctl.Settled c.Placed := by
    intro ctl h
    cases ctl with
    | call _ _ _ _ | start _ _ _ _ _ => exact ⟨h.1.placed, h.2.placed⟩
    | overlap _ _ _ => exact ⟨fun e he => (h.1 e he).placed, h.2.placed⟩
    | atomicBegin _ _ _ => exact ⟨h.1, h.2.placed⟩
    | ret _ | endExecution _ _ _ _ => exact True.intro
    | close _ _ _ | input _ _ => exact h.elim
    | _ => exact Bare.placed h
  cases site : c.siteAt pt with
  | some s =>
    show RowEnds _ _ (c.rowAt pt act)
    simp only [SiteCode.rowAt, site]
    exact siteRow_ends formed site placed act
  | none =>
    show RowEnds _ _ (c.rowAt pt act)
    unfold SiteCode.Placed at placed
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role]
      have same : { pt with caller := none } = pt := by rw [← role]
      exact ends_mono bare (plainRow_ends texts role (by simpa only [same] using stands (.inl role)) act)
    | some r =>
      cases r with
      | call a =>
        simp only [role] at placed
        have run := (Bool.and_eq_true_iff.mp placed.2).1
        simp only [SiteCode.rowAt, site, role, run, ↓reduceIte]
        rcases placed.1 with entry | returned
        · simp only [SourcePt.returnsMember, entry, show ((0 : Nat) == memberReturnPhase) = false from rfl,
            show ((0 : Nat) == discardPhase) = false from rfl, Bool.or_self, Bool.and_false, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte]
          exact memberCallRow_ends placed.2 a
        · simp only [returned, ↓reduceIte]
          exact .finish _ True.intro
      | member w =>
        simp only [role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte]
        split
        · exact w.handBack_ends act True.intro
        · rename_i on
          refine w.row_ends act (fun ctl h => control_placed placed act h ?_) (by decide +kernel)
            (plainRow_ends (c := c.marking) (marking_texts texts) rfl (fun f pi s fn info rows =>
              marking_stands (stands (.inr ⟨⟨w, role⟩, by simpa using on⟩) f pi s fn info rows)) act)
          intro e _ _ _ eq
          subst eq
          exact h.1.placed
      | launch _ _ _ =>
        simp only [role] at placed
        rw [site] at placed
        exact absurd placed.1 (by simp)

end Kernel
