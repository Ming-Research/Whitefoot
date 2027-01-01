module

public import Whitefoot.SafetyProof.RunningKept
public import Whitefoot.SafetyProof.SourceTurns

/-!
# The source's own rows leave the same members running

A row of a function's own statement goes on in the function's own code and enters
only such code, and a row of a member's statement goes on in the member, which it
neither leaves nor launches anything from. So a turn that runs either leaves the
members that run as they were (`Before.ownRunning`, `Before.memberRunning`), and
so does a turn of a strand that waits in either (`waitedRunning`). The names a
turn is read in are then those of the machine after it too.
-/

@[expose] public section


namespace Kernel.MemberEntry

open NamedSteps DescribeProof.MemberStacks SourceJoins
open RunningKept (Keeps)

/-- Each control the first of two rows compared ends with is compared with one of
the other's. -/
theorem along_left {P : Type} {f : Root → Root} {C : Control P → Control P → Prop} {r r' : Row P}
    (along : RowsAlong.Along f C r r') : RowFinishes (fun c => ∃ c', C c c') r := by
  induction along with
  | read p _ ih => exact .read p _ fun v => ih v trivial
  | consume p mark _ ih => exact .consume p _ fun v => ih v trivial
  | write p v _ _ ih => exact .write p v _ ih
  | claim p _ _ _ ih => exact .claim p _ _ fun v => ih v trivial
  | outside why => exact .outside why
  | refused h => exact h.elim
  | finish h => exact .finish _ ⟨_, h⟩

private theorem same_points {f : Root → Root} {d d' : Control SourcePt} (along : RowsAlong.ControlAlong f d d') :
    d'.continuations = d.continuations ∧ d'.entries = d.entries := by
  cases along <;> exact ⟨rfl, rfl⟩

private theorem plain_inside {q : SourcePt} (plain : q.caller = none) : q.inside = none := by
  simp only [SourcePt.inside, plain]

variable {b : Started SiteCode} {ty : SourceTyping} {a : Frame SourcePt}

/-- A row of a function's own statement keeps the members that run. -/
theorem own_keeps (I : CalleeRows.Inputs b ty) (rd : RowsAlong.ReaderFollows b.code.base.params)
    (good : b.code.Good a.point) (caller : a.point.caller = none) (site : b.code.siteAt a.point = none)
    (ord : MemberSelections.Ordinary b.code a.point) : RowFinishes (Keeps a) (b.code.rowAt a.point a.act) := by
  have is : b.code.rowAt a.point a.act =
      sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act := by
    simp [SiteCode.rowAt, site, caller, MemberSelections.ordinary ord]
  have along : RowsAlong.Follows id
      (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act)
      (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act) :=
    RowsAlong.sourceRow_along (fun _ => rfl) rd RootMap.id a.point
  have onward : RowFinishes (Kernel.Onward b.code.base.source a.point a.act)
      (sourceRowOf b.code.base.params b.code.base.source posInfo a.point a.act) :=
    OwedRows.sourceRow_onward I.accepts I.texts (good_steady good caller)
  rw [is]
  refine (along_left (along_ends along onward)).mono ?_
  rintro c ⟨c', follows, _, onto⟩
  obtain ⟨goes, enters⟩ := along_points follows onto
  obtain ⟨on, in_⟩ := same_points follows
  have none_ := plain_inside caller
  exact {
    goes := fun q at_ => (plain_inside (goes q (on ▸ at_)).1).trans none_.symm
    enters := fun e at_ => plain_inside (enters e (in_ ▸ at_)).1
    leaves := fun _ _ => none_
    transfers := fun _ _ _ _ => none_
    launches := fun _ _ _ is => by
      subst is
      cases follows }

/-- A row of a member's statement keeps the members that run. -/
theorem member_keeps (I : CalleeRows.Inputs b ty) (rd : RowsAlong.ReaderFollows b.code.base.params)
    (stay : MembersStayInRegion b.code) (good : b.code.Good a.point) {w : MemberAt}
    (caller : a.point.caller = some (.member w)) (site : b.code.siteAt a.point = none)
    (phase : a.point.phase ≠ memberReturnPhase)
    (ord : MemberSelections.Ordinary b.code.marking { a.point with caller := none }) :
    RowFinishes (Keeps a) (b.code.rowAt a.point a.act) := by
  simp only [SiteCode.Good, caller] at good
  obtain ⟨has, good⟩ := good
  obtain ⟨steady, inside⟩ := good phase
  have source : RowsAlong.Follows id
      (sourceRowOf b.code.marking.base.params b.code.base.source posInfo { a.point with caller := none } a.act)
      (sourceRowOf b.code.marking.base.params b.code.base.source posInfo { a.point with caller := none } a.act) :=
    RowsAlong.sourceRow_along (fun _ => rfl) (rd.marking (c := b.code)) RootMap.id _
  have ends := along_left (along_ends source
    (member_ends I.accepts (sitesFollow_of_formed I.formed) I.texts rd stay inside steady a.act))
  rw [Before.member_row (own := a.act) site caller has phase ord]
  refine w.row_finishes a.act ?_ ends
  rintro c ⟨c', follows, stays, onto, _⟩
  obtain ⟨goes, enters⟩ := along_points follows onto
  obtain ⟨on, in_⟩ := same_points follows
  have moved : (w.control a.act c).continuations = c.continuations.map w.next := by cases c <;> rfl
  have same : (w.control a.act c).entries = c.entries := by cases c <;> rfl
  have within : a.point.inside = some w := by simp only [SourcePt.inside, caller]
  refine ⟨fun q at_ => ?_, fun e at_ => ?_, fun results is => ?_, fun e args rel is => ?_, fun _ _ _ is => ?_⟩
  · rw [moved] at at_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp at_
    rw [within]
    simp only [SourcePt.inside, WaitingPoints.next_caller w (goes x (on ▸ hx)).1]
  · rw [same] at at_
    exact plain_inside (enters e (in_ ▸ at_)).1
  · exfalso
    cases follows <;> first
      | exact absurd stays Bool.false_ne_true
      | simp [MemberAt.control] at is
  · exfalso
    cases follows <;> first
      | exact absurd stays Bool.false_ne_true
      | simp [MemberAt.control] at is
  · cases follows <;> simp [MemberAt.control] at is

/-- Code near a function's own point, or near a member's, is in the same member. -/
theorem near_inside {p q : SourcePt} (near : WaitingPoints.Near p q)
    (role : p.caller = none ∨ ∃ w, p.caller = some (.member w)) : q.inside = p.inside := by
  rcases role with plain | ⟨w, role⟩
  · rw [plain_inside plain, plain_inside (near.plain plain)]
  · simp only [SourcePt.inside, role, near.inner w role]

section Waiting

variable {env : Env} {m m' : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {as : List (Frame SourcePt)}

/-- A turn of a strand that waits at a function's own statement, or a member's,
leaves the same members running. -/
theorem waitedRunning (I : CalleeRows.Inputs b ty) (reach : Reaches b env (Machine.start b) m)
    (taken : stepBy b env m s = some m') (found : m.strand? s = some st) (owes : st.pending = [])
    (frames : st.frames = a :: as) (role : a.point.caller = none ∨ ∃ w, a.point.caller = some (.member w))
    {next : SourcePt} (on : st.mode.onward = some next) : m'.running = m.running :=
  RunningKept.running_waited (strandIds_nodup reach) taken found owes frames on
    (near_inside (WaitingPoints.waiting_near I reach (List.mem_of_find?_eq_some found) frames on) role)

end Waiting

namespace Before

variable {Ty : Type} {nodes : NodeMap SourcePt Ty} {tests : StrandId → List Held → Test}
  {steps : StrandId → Nat → Nat} {env env' : Env} {ms : Nat → Machine SourcePt} {i : Nat}
  {n : Machine (InOrder.Point SourcePt)} {s : StrandId} {st : Strand SourcePt} {as : List (Frame SourcePt)}

/-- After a turn at a function's own statement the same members run. -/
theorem ownRunning (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (rd : RowsAlong.ReaderFollows b.code.base.params) (found : (ms i).strand? s = some st)
    (owes : st.pending = []) (runs : st.mode = .run) (frames : st.frames = a :: as)
    (caller : a.point.caller = none) (site : b.code.siteAt a.point = none)
    (ord : MemberSelections.Ordinary b.code a.point) : (ms (i + 1)).running = (ms i).running := by
  have here := B.placed I
  obtain ⟨_, t, evs, ctl, row⟩ := step_row B.taken found owes runs frames
  exact RunningKept.running_row here.inv.nd here.inv.inv B.taken found owes runs frames row
    (own_execRow_finishes st.reach (own_keeps I rd (B.good I found frames) caller site ord) row)

/-- After a turn at a statement of a member the same members run. -/
theorem memberRunning (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (rd : RowsAlong.ReaderFollows b.code.base.params) (stay : MembersStayInRegion b.code)
    (found : (ms i).strand? s = some st) (owes : st.pending = []) (runs : st.mode = .run)
    (frames : st.frames = a :: as) {w : MemberAt} (caller : a.point.caller = some (.member w))
    (site : b.code.siteAt a.point = none) (phase : a.point.phase ≠ memberReturnPhase)
    (ord : MemberSelections.Ordinary b.code.marking { a.point with caller := none }) :
    (ms (i + 1)).running = (ms i).running := by
  have here := B.placed I
  obtain ⟨_, t, evs, ctl, row⟩ := step_row B.taken found owes runs frames
  exact RunningKept.running_row here.inv.nd here.inv.inv B.taken found owes runs frames row
    (own_execRow_finishes st.reach (member_keeps I rd stay (B.good I found frames) caller site phase ord) row)

end Before

#print axioms waitedRunning
#print axioms Before.ownRunning
#print axioms Before.memberRunning

end Kernel.MemberEntry
