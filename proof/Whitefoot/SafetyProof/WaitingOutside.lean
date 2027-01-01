module

public import Whitefoot.CalleeRoles
public import Whitefoot.MachineKeyProof
public import Whitefoot.DescribeProof.MemberRunAtomic

/-!
# A strand waits at an atomic statement only outside every member

No member of a site holds an atomic statement, so no row that a member runs
begins one (`quiet`). A waiting strand's header is the one its row gave it
(`waitingHeader_of_rows`), for any header the rows agree with. At a point whose
rows begin no atomic statement that header could be changed freely, so no strand
waits there (`waiting_plain`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.WaitingOutside

open SourceJoins

/-- The control begins an atomic statement. -/
def Begins (ctl : Control SourcePt) : Prop := ∃ o h n, ctl = .atomicBegin o h n

private theorem site_quiet (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    RowFinishes (fun ctl => ¬ Begins ctl) (siteRow prm src s pt act) := by
  unfold siteRow
  dsimp only
  repeat' first
    | exact .outside _
    | exact .finish _ (by rintro ⟨_, _, _, eq⟩; cases eq)
    | exact readRefs_finishes _ (fun _ => .finish _ (by rintro ⟨_, _, _, eq⟩; cases eq)) _ _
    | split

/-- **No row of a member begins an atomic statement.** -/
theorem quiet {c : SiteCode} {pt : SourcePt} (formed : SitesFormed c) (good : c.Good pt) (role : pt.caller ≠ none)
    (act : ActId) : RowFinishes (fun ctl => ¬ Begins ctl) (Code.rowAt c pt act) := by
  cases is : pt.caller with
  | none => exact absurd is role
  | some r =>
    have source : RowFinishes (fun ctl => ¬ Begins ctl) (sourceRowOf c.base.params c.base.source posInfo pt act) := by
      unfold sourceRowOf sourceRowWith
      rw [is]
      exact .outside _
    cases r with
    | member w =>
      unfold SiteCode.Good at good
      simp only [is] at good
      show RowFinishes _ (c.rowAt pt act)
      cases site : c.siteAt pt with
      | some s =>
        simp only [SiteCode.rowAt, site]
        exact site_quiet _ _ _ _ _
      | none =>
        simp only [SiteCode.rowAt, site, is]
        split
        · split
          · exact w.handBack_finishes act (by rintro ⟨_, _, _, eq⟩; cases eq)
          · rename_i phase
            have near := (good.2 fun eq => phase (beq_iff_eq.mpr eq)).2
            refine w.row_finishes act (Q := fun ctl => ¬ Begins ctl) ?_ (c.marking.plainRow_finishes _ _ ?_
              (fun _ => by rintro ⟨_, _, _, eq⟩; cases eq) (fun _ _ _ _ => by rintro ⟨_, _, _, eq⟩; cases eq))
            · rintro ctl no ⟨o, h, n, eq⟩
              cases ctl with
              | atomicBegin o' h' n' => exact no ⟨o', h', n', rfl⟩
              | _ => simp [MemberAt.control] at eq
            · refine (sourceRowWith_fromSource (fun q _ => q) c.marking.base.params c.base.source posInfo
                { pt with caller := none } act).mono ?_
              rintro ctl ok ⟨o, h, n, rfl⟩
              obtain ⟨_, g, pi, found, info, kind⟩ := ok
              unfold posInfo at info
              obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.mp info
              exact DescribeProof.MemberStacks.notInMember formed good.1 (near.2.1.symm.trans found) near.2.2 at_ kind
        · exact source
    | _ =>
      refine c.rowAt_cases pt act (fun _ _ => site_quiet _ _ _ _ _) source (fun none_ => ?_)
        (.finish _ (by rintro ⟨_, _, _, eq⟩; cases eq))
        (fun w => w.handBack_finishes act (by rintro ⟨_, _, _, eq⟩; cases eq))
        (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => by rintro ⟨_, _, _, eq⟩; cases eq)
        (fun w role' _ => ?_)
      · rw [is] at none_
        cases none_
      · rw [is] at role'
        cases role'

/-- **A strand that waits at an atomic statement waits outside every member.** -/
theorem waiting_plain {c : Started SiteCode} {ty : SourceTyping} {env : Env} {m : Machine SourcePt}
    (inputs : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m) {x : Strand SourcePt}
    (mem : x ∈ m.strands) {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (mode : x.mode = .atomic o h seen next) {f : Frame SourcePt} {callers : List (Frame SourcePt)}
    (frames : x.frames = f :: callers) : f.point.caller = none := by
  apply Classical.byContradiction
  intro role
  have settle := siteCode_rowsSettle (c := c) inputs.accepts inputs.formed (sitesFollow_of_formed inputs.formed)
    inputs.texts inputs.once
  have good : c.code.Good f.point :=
    (SourceStops.settled settle reach x mem).1 f (by rw [frames]; exact List.mem_cons_self)
  let hdr := fun pt act => if pt = f.point then { h with readOnly := !h.readOnly } else c.code.headerAt pt act
  have rows : RowsGive c.code hdr (fun _ => True) := by
    intro pt act
    by_cases here : pt = f.point
    · subst here
      apply (quiet inputs.formed good role act).mono
      intro ctl no
      cases ctl
      case atomicBegin o' h' n' => exact (no ⟨o', h', n', rfl⟩).elim
      all_goals first | exact True.intro | exact fun _ _ => True.intro
    · apply (c.code.givesHeaders pt act).mono
      intro ctl given
      cases ctl
      case atomicBegin => simpa only [GivenControl, hdr, ite_eq_right here] using given
      all_goals exact given
  obtain ⟨g, rest, stack, same⟩ := waitingHeader_of_rows (c := c) rows reach mem mode
  rw [frames] at stack
  cases stack
  have bit : h.readOnly = !h.readOnly := by
    simpa only [hdr, ite_eq_left rfl] using congrArg Atomic.readOnly same
  cases b : h.readOnly <;> rw [b] at bit <;> cases bit

/-- The test such a strand evaluates is the one its statement's header has. -/
theorem waiting_header {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) {x : Strand SourcePt} (mem : x ∈ m.strands) {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt} (mode : x.mode = .atomic o h seen next) {f : Frame SourcePt}
    {callers : List (Frame SourcePt)} (frames : x.frames = f :: callers) :
    h.test = (c.code.headerAt f.point f.act).test := by
  obtain ⟨g, rest, stack, same⟩ := waitingHeader_of_rows (c := c) c.code.givesHeaders reach mem mode
  rw [frames] at stack
  cases stack
  have test := congrArg Atomic.test same
  exact test

#print axioms waiting_plain

end Kernel.WaitingOutside
