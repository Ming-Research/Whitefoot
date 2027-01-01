module

public import Whitefoot.FormedRows.Launch
public import Whitefoot.MemberRowsProof

/-! # Redirecting a row into a member

The no-tail result is needed on the original row, before redirection
can replace a tail transfer by an outside reason. The entries of callees
are unchanged, while the member redirects its own continuations.
-/

@[expose] public section


namespace Kernel.FormedRows

def SafeRow (c : SiteCode) (row : Row SourcePt) :=
  Ends True row ∧ RowFinishes (fun ctl => ∀ q ∈ ctl.reaches, Valid c q) row

variable {c : SiteCode} {row : Row SourcePt} {f : SourceFn} {w : MemberAt}
  {ctl : Control SourcePt} {act : ActId} {pt : SourcePt}

theorem finishes_of {K : Control SourcePt → Prop} (h : RowEnds K Other row) :
    RowFinishes K row := by
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | consume _ _ _ ih => exact .consume _ _ ih
  | write _ _ _ _ ih => exact .write _ _ _ ih
  | claim _ _ _ _ ih => exact .claim _ _ _ ih
  | outside => exact .outside _
  | finish _ ok => exact .finish _ ok

theorem safe_of (h : RowSteps c row) : SafeRow c row :=
  ⟨RowEnds.weaken (ctl := Step c) (fun _ ok => ok.1) h, finishes_of (RowEnds.weaken (ctl := Step c) (fun _ ok => ok.2) h)⟩

theorem phase_marked {pos : SPos} {ph : Nat} :
    Phase c.marking.base.params c.base.source f pos ph ↔ Phase c.base.params c.base.source f pos ph :=
  ⟨fun h => ⟨h.bound, h.discard, h.release, h.guard⟩, fun h => ⟨h.bound, h.discard, h.release, h.guard⟩⟩

private theorem moved_reaches (formed : SourceFormed c.base.params c.base.source)
    (fn : c.base.source.fn? f.name = some f) (name : w.fn = f.name)
    (flow : PlainFlow c.marking f False ctl) :
    ∀ q ∈ (w.control act ctl).reaches, Valid c q := by
  rcases flow with flow | ⟨p, lo, hi, refs, rfl⟩
  · have keep : ∀ q, Next c.marking.base.params c.base.source f q → Valid c (w.next q) := by
      intro q h
      have lookup : c.base.source.fn? q.fn = some f := by rw [h.1]; exact fn
      exact Valid.next lookup (name.trans h.1.symm) h.2.1 (phase_marked.mp h.2.2)
    intro q mem
    cases ctl <;> simp [MemberAt.control, Control.reaches, Control.entries, Control.memberEntries,
      Control.continuations] at mem
    all_goals simp only [Flow] at flow
    all_goals first
      | contradiction
      | (rcases mem with rfl | rfl; exact Valid.entry formed flow.1; exact keep _ flow.2)
      | (subst q; first | exact keep _ flow | exact keep _ flow.2 | exact Valid.entry formed flow.2)
  · change ∀ q ∈ [w.next
      {fn := f.name, pos := p, phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none)}], Valid c q
    rw [← name]
    intro q mem
    cases List.mem_singleton.mp mem
    exact Valid.launch_next (f := f) (w := w) (by rw [name]; exact fn) _ _

theorem member_safe (formed : SourceFormed c.base.params c.base.source)
    (sites : SitesFormed c) (permitted : SitesPermitted c)
    (valid : Valid c pt) (role : pt.caller = some (.member w)) (member : c.hasMember w = true) :
    SafeRow c (w.row act (c.marking.plainRow {pt with caller := none} act)) := by
  simp only [Valid, role] at valid
  obtain ⟨named, inside, f, found, phase⟩ := valid
  have key := fn_named found
  have fn : c.base.source.fn? f.name = some f := by rw [key]; exact found
  have no : DescribeProof.Formed.prodAt f.body pt.pos = some "return_stmt" → False := by
    intro ret
    obtain ⟨t, atPos, prod⟩ := Option.map_eq_some_iff.mp ret
    exact member_no_return (f := f) permitted member (by rw [named]; exact found) inside atPos prod
  have marked : SourceFormed c.marking.base.params c.marking.base.source :=
    ⟨formed.derived, formed.functions, formed.main, formed.placed, formed.callee,
      formed.operation, formed.outcome, formed.supplied⟩
  have plain := plain_ends (c := c.marking) (act := act) marked fn (loop_kind sites fn)
    (phase_marked.mpr phase) no
  have eq : ({ pt with caller := none } : SourcePt) =
      {fn := f.name, pos := pt.pos, phase := pt.phase} := by rw [key]
  rw [eq]
  constructor
  · apply move_row
    refine RowEnds.weaken ?_ plain
    intro control h
    rcases h with h | ⟨_, _, _, _, rfl⟩
    · exact h.finish
    · exact True.intro
  · exact w.row_finishes act (fun _ h => moved_reaches formed fn (named.trans key.symm) h)
      (finishes_of plain)

end Kernel.FormedRows
