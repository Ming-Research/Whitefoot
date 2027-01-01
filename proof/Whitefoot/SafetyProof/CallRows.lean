module

public import Whitefoot.DescribeProof.ReferentVersions.WrittenRows
public import Whitefoot.SafetyProof.EdgeSettling

/-! # The effect rows list what the calls of one history write (part L8, #2259)

`CallRowsListed` follows from `CallWritesListed`, which speaks of the source
alone (#2170), for the calls that one history has made. Each of them ran its
row at a strict predecessor of the newest machine, and the row's own evidence
there names its node. Nothing is asked of the newest machine, and no other run
is spoken of. -/

@[expose] public section


namespace Kernel.SafetyAssembly.Input

open DescribeProof ReferentVersions StateProof PrefixInduction ReadyArrivalsProof SourceJoins

variable {R : Reader} {src : SourceProgram} {m : Event} {xs : Path} {s : StrandId} {act : ActId}

/-- The effect row of a function has a write entry for each parameter that a
call made in this history can write under. The rows before the newest machine
are read under any one valuation `val`. -/
theorem callRowsListed {w : Witness R} {env : Env} {start : EntryStart} {received : start.Formed}
    {fn : SourceFn} {body : Body R.BodyTy} (row : FnRow R w src fn body) (member : fn ∈ (R.source src).fns)
    (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (views : letI := R.bodyTypes src
      ViewsAgree (R.cells src) (R.answers src) (R.bodies src) (R.functions src) (R.nodeStates src) w.views)
    (callees : CalleesNamed w src)
    (callWrites : CallWritesListed ((R.symbolic src).calls (R.derives src)) w.nodeOf.node
      (contributedPaths (R.functions src) (R.nodeStates src) w.views))
    (ex : Execution (R.started src start received) env (m :: xs))
    (calls : ∀ u ∈ xs, u.CallsOrLaunch (R.code src)) {val : Machine SourcePt → Frame SourcePt → Valuation}
    (rows : ∀ u ys, u :: ys <:+ xs →
      RowsRealize (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf val u) :
    CallRowsListed R src s act fn.name body.row (m :: xs) := by
  intro ms p a prior within _ name q a1 args a2 ended pre post info st into state e mem t target d formal
  obtain ⟨now, before, made, earlier, g, strand, store, events, c, atEnd, params, sub, called, point, _, ends, _⟩ :=
    ended
  have past : made :: earlier <:+ xs := by
    refine called.before.trans ?_
    rcases List.suffix_cons_iff.mp (sub.trans within) with eq | shorter
    · rw [(List.cons.inj eq).2]
      exact List.suffix_refl _
    · exact (List.suffix_cons _ _).trans shorter
  have reach := newest_reached (execution_suffix _ made earlier ex (past.trans (List.suffix_cons _ _)))
  obtain ⟨live, found_, found, _, pend, mode, rest, frames⟩ := called.ready
  obtain rfl := Option.some.inj (found.symm.trans called.running)
  have running : RunningFrame (R.started src start received) env made s found_ g :=
    ⟨reach, live, found, pend, mode, rest, frames⟩
  rcases (rows made earlier past s found_ g rest running frames).2 with ⟨i, j, node, real, _⟩ | ⟨_, _, _, last⟩
  · unfold frameRealizes frameRealizesAt at real
    obtain ⟨⟨_, _, _⟩, looked, _⟩ := (Option.any_eq_true _ _).mp real
    obtain ⟨_, hb, _, hn, _⟩ := nodeAt?_some looked
    exact row.call_listed accepts views callees callWrites member name point node hb hn into state mem target formal
  · exfalso
    obtain ⟨only, _, apart, _⟩ := MemberControl.handover last
    have ran := called.row
    have only : Code.rowAt (R.code src) g.point g.act = .finish (.ret []) := only
    rw [only, execRow] at ran
    cases ran
    have inside : ∃ callee targs t own r, CalledInPlace R src made s g callee targs t own r := by
      cases ends with
      | inPlace _ callee targs t own r _ _ inside => exact ⟨callee, targs, t, own, r, inside⟩
    obtain ⟨_, _, _, _, _, inside⟩ := inside
    have there := List.mem_of_find?_eq_some found
    have head : g ∈ found_.frames := by rw [frames]; exact List.mem_cons_self
    have here := (calls made (past.subset List.mem_cons_self) found_ there g head).1
    rcases here with plain | ⟨_, role⟩ | ⟨_, launch⟩
    · exact apart (MemberStacks.readAct_of_none (MemberStacks.memberOf_plain plain)).symm
    · have settle := siteCode_rowsSettle (c := R.started src start received) accepts.contexts formed
        (sitesFollow_of_formed formed) texts once
      exact call_member_enters ((SourceStops.settled settle reach found_ there).1 g head) role inside
    · have bare : g.point.memberOf = none := by
        simp [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, launch]
      exact apart (MemberStacks.readAct_of_none bare).symm

#print axioms callRowsListed

end Kernel.SafetyAssembly.Input
