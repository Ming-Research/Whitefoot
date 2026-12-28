import Whitefoot.DescribeProof.Expressions.GuardWalks

/-!
# Which statement supplies a waiting header (#2182)

The default of `atomicHeaderAt` at a failed lookup has a trivially true
test. A waiting frame can never have obtained that default. At any point
whose rows cannot begin an atomic statement we could change the header
lookup freely without affecting the rows. The waiting frame fixes even
the read-only bit of that lookup.
-/

namespace Kernel.DescribeProof

open Others

def HeaderSite (prm : RowParams) (source : Source) (pt : SourcePt) : Prop :=
  ∃ fn pi k ro, source.fn? pt.fn = some fn ∧ posInfo fn pt.pos = some pi ∧ pi.stmt.prod = "atomic_stmt" ∧
    atomicChoice prm source pt (atomicTargets pi.stmt).length = .ok (k, ro)

private theorem no_header (prm : RowParams) (source : Source) (pt : SourcePt) (act : ActId)
    (missing : ¬ HeaderSite prm source pt) (hdr : SourcePt → ActId → Atomic) :
    RowFinishes (GivenControl hdr (fun _ => True) pt act) (sourceRowOf prm source posInfo pt act) := by
  by_cases site : ∃ fn pi, source.fn? pt.fn = some fn ∧ posInfo fn pt.pos = some pi ∧ pi.stmt.prod = "atomic_stmt"
  · obtain ⟨fn, pi, found, info, kind⟩ := site
    apply (atomicRow_choice (prm := prm) found info kind act).mono
    intro ctl ok
    cases ctl
    case atomicBegin o h next =>
      obtain ⟨k, ro, choice⟩ := ok o h next rfl
      exact (missing ⟨fn, pi, k, ro, found, info, kind, choice⟩).elim
    all_goals first | exact True.intro | exact fun _ _ => True.intro
  · apply (sourceRowWith_fromSource (fun p _ => p) prm source posInfo pt act).mono
    intro ctl ok
    cases ctl
    case atomicBegin => exact (site ok.2).elim
    all_goals first | exact True.intro | exact fun _ _ => True.intro

theorem waiting_site {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {s : StrandId} {strand : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (found : m.strand? s = some strand) (mode : strand.mode = .atomic o header seen next)
    (frames : strand.frames = f :: callers) : HeaderSite (R.params src) (R.source src) f.point := by
  apply Classical.byContradiction
  intro missing
  have plain := never_member h free reach found (f := f) (by rw [frames]; exact List.mem_cons_self)
  let c := R.code src
  let hdr := fun pt act => if pt = f.point then { header with readOnly := !header.readOnly } else c.headerAt pt act
  have rows : RowsGive c hdr (fun _ => True) := by
    intro pt act
    by_cases here : pt = f.point
    · subst pt
      have srcRow := no_header c.base.params c.base.source f.point act missing hdr
      refine c.rowAt_cases f.point act (fun _ _ => ?_) srcRow
        (fun _ => c.plainRow_finishes _ _ srcRow (fun _ => trivial) (fun _ _ _ _ => fun _ _ => trivial))
        (.finish _ True.intro) (fun w => w.handBack_finishes act True.intro)
        (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
        fun w role _ => absurd role (plain w)
      unfold siteRow
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ True.intro
        | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
        | split
    · apply (c.givesHeaders pt act).mono
      intro ctl given
      cases ctl
      case atomicBegin => simpa only [GivenControl, hdr, ite_eq_right here] using given
      all_goals exact given
  obtain ⟨g, rest, stack, same⟩ := waitingHeader_of_rows (c := R.started src start received) rows reach
    (List.mem_of_find?_eq_some found) mode
  rw [frames] at stack
  cases stack
  have bit : header.readOnly = !header.readOnly := by
    simpa only [hdr, ite_eq_left rfl] using congrArg Atomic.readOnly same
  cases b : header.readOnly <;> rw [b] at bit <;> cases bit

end Kernel.DescribeProof
