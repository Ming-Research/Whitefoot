module

public import Whitefoot.ConcurrencyProof.WaitLaunch
public import Whitefoot.ConcurrencyProof.WaitFrames

/-! # Every waiting row below a member is marked at its launch

The phase and region facts come from the same entry and row proofs as
the joins invariant. No condition on the scheduling choice is needed. -/

@[expose] public section


namespace Kernel

namespace WaitPoints

open SourceJoins WaitFrames

variable {c : SiteCode} {p : SourcePt} {act : ActId} {ty : SourceTyping}
  {Q : Type} {views : SourcePt → SiteView Q}

private theorem combine {ctl : Control SourcePt}
    (kept : (siteOwing c.base.source).Keeps p act ctl) (onto : ctl.Onto c.Good)
    (flows : Flows c p ctl) (idx : Indexed c (views p) ctl) :
    WaitFrames.Carries c.Good (Flag c) (views p) p ctl := by
  refine ⟨fun wait => Classical.byContradiction fun no => (flows no).1 wait, ?_, idx⟩
  have next : ∀ q, c.Good q → (¬ Flag c p → ¬ Flag c q) →
      c.Good q ∧ (Flag c q → Flag c p) :=
    fun _ good back => ⟨good, fun flag => Classical.byContradiction fun no => back no flag⟩
  have more := fun no => (flows no).2
  cases ctl with
  | ret _ | endExecution _ _ _ _ => exact trivial
  | input _ _ | close _ _ _ => exact kept.elim
  | call _ _ _ _ | start _ _ _ _ _ =>
    exact ⟨next _ onto.2 (fun no => (more no).2), next _ onto.1 (fun no => (more no).1)⟩
  | overlap _ _ _ =>
    exact ⟨next _ onto.2 (fun no => (more no).2),
      fun e mem => next _ (onto.1 e mem) (fun no => (more no).1 e mem)⟩
  | _ => exact next _ onto more

theorem assignment {code : Started SiteCode} (h : Checks code.code ty)
    (tells : ViewsTellWaits code.code views) :
    Assignment code views code.code.Good (Flag code.code) := by
  refine ⟨(entry_kept (c := code.code)).1, ?_⟩
  intro p act good
  have onward := rowAt_onward (act := act) h.accepts h.formed (sitesFollow_of_formed h.formed) h.texts good
  have flow : RowFinishes (fun ctl => Flows code.code p ctl ∧ Indexed code.code (views p) ctl)
      (Code.rowAt code.code p act) := by
    cases site : code.code.siteAt p with
    | none => exact finishes_and (ordinary h good site) (ordinary_indexed site _)
    | some s =>
      show RowFinishes _ (code.code.rowAt p act)
      simp only [SiteCode.rowAt, site]
      exact launch h tells site good
  exact (finishes_and onward flow).mono fun _ both =>
    combine (views := views) both.1.1 both.1.2 both.2.1 both.2.2

end WaitPoints

variable {c : Started SiteCode} {ty : SourceTyping} {Q : Type} {views : SourcePt → SiteView Q}
  {env : Env}

/-- This includes a row still facing a member in a terminal machine. -/
theorem siteCode_waitingRowsIn (checks : WaitPoints.Checks c.code ty) (tells : ViewsTellWaits c.code views)
    (m : Machine SourcePt) : WaitingRowsIn c (viewsAt c views m) env m :=
  WaitFrames.covers (WaitPoints.assignment (code := c) checks tells)

theorem siteCode_membersWaitAsTold (checks : WaitPoints.Checks c.code ty) (tells : ViewsTellWaits c.code views) :
    MembersWaitAsTold c env views :=
  WaitFrames.membersWaitAsTold (WaitPoints.assignment (code := c) checks tells)

#print axioms siteCode_waitingRowsIn
#print axioms siteCode_membersWaitAsTold

end Kernel
