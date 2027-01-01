module

public import Whitefoot.ConcurrencyProof.StandingFrames
public import Whitefoot.DescribeProof.LoopHeader
public import Whitefoot.SafetyProof.FirstHomes
public import Whitefoot.SafetyProof.LaunchBinder
public import Whitefoot.SafetyProof.LaunchHeader
public import Whitefoot.SafetyProof.StarterFacts

/-! # The row that saves what a launch gives its members

Only the guard of a counted loop and the reference reads before a run go
on at a point that holds launch arguments. No other frame waits there,
and none owes a release there. The last change of a starter's record
before its launch is therefore the execution of one of these rows. -/

@[expose] public section


namespace Kernel.MemberEntry.SavedTurn
open CallProof RowReasons SourceJoins

/-- A point that holds what the members are given. -/
def Holds (q : SourcePt) : Prop :=
  ∃ bounds refs inside, q.caller = some (.launch bounds refs inside)

/-- No point the control goes on at or enters holds launch arguments. -/
def Free (ctl : Control SourcePt) : Prop :=
  ctl.LeadsTo (fun q => ¬ Holds q) (fun q => ¬ Holds q) (fun q => ¬ Holds q)

/-- If a guard saves arguments they include a range and stay at its loop. -/
def Ranged (pt q : SourcePt) : Prop :=
  ∀ bounds refs inside, q.caller = some (.launch bounds refs inside) →
    q.fn = pt.fn ∧ q.pos = pt.pos ∧ bounds.isSome = true

/-- What a row can do about launch arguments. -/
def Turn (c : SiteCode) (pt : SourcePt) (ctl : Control SourcePt) : Prop :=
  Free ctl ∨
  (∃ s, c.siteAt pt = some s ∧ s.form = .run ∧
    ∃ refs, ctl = .goto { pt with caller := some (.launch none refs pt.inside) }) ∨
  (pt.phase = 2 ∧ c.isLoop pt.fn pt.pos = true ∧
    (pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧
      c.hasMember w = true ∧ w.region.isPrefixOf pt.pos = true) ∧
    ∃ q, ctl = .goto q ∧ Ranged pt q)

theorem plain_free {q : SourcePt} (plain : q.caller = none) : ¬ Holds q := by
  rintro ⟨_, _, _, saved⟩
  cases plain.symm.trans saved

theorem next_free (w : MemberAt) {q : SourcePt} (plain : q.caller = none) : ¬ Holds (w.next q) := by
  rintro ⟨_, _, _, saved⟩
  unfold MemberAt.next at saved
  split at saved
  · split at saved
    · rename_i source
      cases plain.symm.trans source
    · cases saved
  · cases saved

private theorem next_ranged (w : MemberAt) {pt q : SourcePt} (ranged : Ranged pt q) : Ranged pt (w.next q) := by
  intro bounds refs inside saved
  unfold MemberAt.next at saved ⊢
  split at saved
  · rename_i within
    rw [ite_eq_left within]
    split at saved
    · rename_i source
      cases saved
      exact ranged _ _ _ source
    · cases saved
  · cases saved

private theorem back_free (inside : Option MemberAt) {q : SourcePt} (plain : q.caller = none) :
    ¬ Holds (backTo inside q) := by
  cases inside with
  | none => exact plain_free plain
  | some w => exact next_free w plain

private theorem settled_free {ctl : Control SourcePt}
    (h : ctl.Settled (fun q : SourcePt => q.caller = none)) : Free ctl := by
  cases ctl with
  | goto _ | join _ | joinOne _ _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _
    | host _ _ _ _ _ _ => exact plain_free h
  | atomicBegin _ _ _ => exact plain_free h.2
  | ret _ | endExecution _ _ _ _ => exact True.intro
  | call _ _ _ _ | start _ _ _ _ _ => exact ⟨plain_free h.2, plain_free h.1⟩
  | tail _ _ _ => exact plain_free h
  | overlap _ _ _ => exact ⟨plain_free h.2, fun e he => plain_free (h.1 e he)⟩
  | close _ _ _ | input _ _ => exact h.elim

private theorem member_free (w : MemberAt) (own : ActId) {ctl : Control SourcePt}
    (h : ctl.Settled (fun q : SourcePt => q.caller = none)) : Free (w.control own ctl) := by
  cases ctl with
  | goto _ | join _ | joinOne _ _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _
    | host _ _ _ _ _ _ => exact next_free w h
  | atomicBegin _ _ _ => exact next_free w h.2
  | ret _ | endExecution _ _ _ _ => exact True.intro
  | call _ _ _ _ | start _ _ _ _ _ => exact ⟨next_free w h.2, plain_free h.1⟩
  | tail _ _ _ => exact plain_free h
  | overlap _ _ _ =>
    refine ⟨next_free w h.2, fun e he => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact next_free w (h.1 x hx)
  | close _ _ _ | input _ _ => exact h.elim

private theorem finishes {K : Control SourcePt → Prop} {out : String → Prop} {row : Row SourcePt}
    (h : RowEnds K out row) : RowFinishes K row := by
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | consume _ _ _ ih => exact .consume _ _ ih
  | write _ _ _ _ ih => exact .write _ _ _ ih
  | claim _ _ _ _ ih => exact .claim _ _ _ ih
  | outside => exact .outside _
  | finish _ ok => exact .finish _ ok

/-! ## The rows -/

private theorem site_turn (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    RowFinishes (fun ctl => Free ctl ∨ s.form = .run ∧
      ∃ refs, ctl = .goto { pt with caller := some (.launch none refs pt.inside) })
      (siteRow prm src s pt act) := by
  unfold siteRow
  split
  · exact .outside _
  · split
    · rename_i form
      split
      · split
        · exact .outside _
        · rename_i ms ok
          split
          · exact .outside _
          · refine .finish _ (.inl ⟨back_free _ rfl, fun e he => ?_⟩)
            obtain ⟨_, _, entry⟩ := SourceCopies.mapM_ok_mem ok e he
            obtain ⟨_, _, ⟨_, _, eq⟩ | eq⟩ := siteMember_entry entry
            · rw [eq]
              rintro ⟨_, _, _, saved⟩
              cases saved
            · rw [eq]
              exact next_free _ rfl
      · exact readRefs_finishes _ (fun refs => .finish _ (.inr ⟨form, refs, rfl⟩)) _ _
    · split
      · refine .finish _ (.inl ⟨back_free _ rfl, fun e he => ?_⟩)
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact next_free _ rfl
      · exact .outside _

private theorem plain_turn {c : SiteCode} {pt : SourcePt} (texts : ReaderTexts c.base.params c.base.source)
    (plain : pt.caller = none)
    (stands : ∀ fn pi s, c.base.source.fn? pt.fn = some fn → posInfo fn pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source fn pt s) (act : ActId) :
    RowFinishes (fun ctl => ctl.Settled (fun q : SourcePt => q.caller = none) ∨
      pt.phase = 2 ∧ c.isLoop pt.fn pt.pos = true ∧ ∃ q, ctl = .goto q ∧ Ranged pt q) (c.plainRow pt act) := by
  have ends : RowEnds (Control.Settled (fun q : SourcePt => q.caller = none)) RowFine
      (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    sourceRowWith_ends (mk := fun q _ => q) texts (fun _ _ h => h) posInfo plain (stands _ _ _) act
  have source : RowFinishes (fun ctl => ctl.Settled (fun q : SourcePt => q.caller = none) ∨
      pt.phase = 2 ∧ c.isLoop pt.fn pt.pos = true ∧ ∃ q, ctl = .goto q ∧ Ranged pt q)
      (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    (finishes ends).mono fun _ => .inl
  unfold SiteCode.plainRow
  split
  · exact source
  · split
    · rename_i guard
      obtain ⟨phase, loop⟩ := Bool.and_eq_true_iff.mp guard
      have phase : pt.phase = 2 := beq_iff_eq.mp phase
      unfold loopHeaderRow
      split
      · exact .outside _
      · refine .read _ _ fun _ => .read _ _ fun _ => ?_
        split
        · split
          · refine readRefs_finishes _ (fun _ => .finish _ (.inr ⟨phase, loop, _, rfl, ?_⟩)) _ _
            intro _ _ _ saved
            cases saved
            exact ⟨rfl, rfl, rfl⟩
          · exact .finish _ (.inl plain)
        · exact .outside _
    · split
      · unfold loopEndRow
        split
        · exact .outside _
        · refine .read _ _ fun _ => ?_
          split
          · exact .write _ _ _ (.finish _ (.inl plain))
          · exact .outside _
      · split
        · unfold edge
          repeat' first
            | exact .outside _
            | exact .finish _ (.inl (by exact rfl))
            | dsimp only
            | split
        · exact source

/-- The row at any point an execution reaches either saves nothing or is
one of the two that do. -/
theorem of_row {code : Started SiteCode} {ty : SourceTyping} (inputs : CalleeRows.Inputs code ty)
    {pt : SourcePt} {act : ActId} (good : code.code.Good pt) {r : StrandReach} {s t : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (row : execRow r (Code.rowAt code pt act) s [] = .ok t events ctl) : Turn code.code pt ctl := by
  change execRow r (code.code.rowAt pt act) s [] = _ at row
  cases site : code.code.siteAt pt with
  | some z =>
    simp only [SiteCode.rowAt, site] at row
    rcases own_execRow_finishes r (site_turn _ _ z pt act) row with free | ⟨form, refs, rfl⟩
    · exact .inl free
    · exact .inr (.inl ⟨z, site, form, refs, rfl⟩)
  | none =>
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role] at row
      rcases own_execRow_finishes r (plain_turn (c := code.code) inputs.texts role
        (fun _ _ _ fn info rows => rows_stand inputs.accepts inputs.texts inputs.once
          (good_steady good role) fn info rows) act) row with settled | ⟨phase, loop, q, rfl, ranged⟩
      · exact .inl (settled_free settled)
      · exact .inr (.inr ⟨phase, loop, .inl role, q, rfl, ranged⟩)
    | some caller =>
      cases caller with
      | launch _ _ _ =>
        simp only [SiteCode.Good, role, site] at good
        cases good.1
      | call a =>
        rcases DescribeProof.MemberStacks.call_row inputs.accepts inputs.texts inputs.once good role
          (act := act) row with rfl | ⟨_, _, _, rfl, plain, _⟩
        · exact .inl True.intro
        · refine .inl ⟨?_, plain_free plain⟩
          rintro ⟨_, _, _, saved⟩
          simp [memberReturn] at saved
      | member w =>
        have placed := good.placed
        simp only [SiteCode.Placed, role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte] at row
        by_cases on : pt.phase = memberReturnPhase
        · simp only [on, beq_self_eq_true, ↓reduceIte] at row
          have last := own_execRow_finishes r
            (w.handBack_finishes act (Q := fun ctl => ctl = .ret []) rfl) row
          subst last
          exact .inl True.intro
        · have off : (pt.phase == memberReturnPhase) = false := by simpa using on
          simp only [off, Bool.false_eq_true, ↓reduceIte] at row
          have base := plain_turn (c := code.code.marking) (pt := {pt with caller := none})
            (marking_texts inputs.texts) rfl (fun fn pi s found info rows => marking_stands
              (good_stands (pt := pt) inputs.accepts inputs.texts inputs.once good
                (.inr ⟨⟨w, role⟩, on⟩) fn pi s found info rows)) act
          have moved := w.row_finishes act (Q' := fun ctl => Free ctl ∨
              pt.phase = 2 ∧ code.code.isLoop pt.fn pt.pos = true ∧ ∃ q, ctl = .goto q ∧ Ranged pt q)
            (fun _ ok => by
              rcases ok with settled | ⟨phase, loop, q, rfl, ranged⟩
              · exact .inl (member_free w act settled)
              · exact .inr ⟨phase, loop, w.next q, rfl, next_ranged w ranged⟩) base
          rcases own_execRow_finishes r moved row with free | ⟨phase, loop, q, eq, ranged⟩
          · exact .inl free
          · have within := good
            simp only [SiteCode.Good, role] at within
            obtain ⟨_, _, _, region⟩ := within.2 on
            exact .inr (.inr ⟨phase, loop, .inr ⟨w, role, placed, List.isPrefixOf_iff_prefix.mpr region⟩,
              q, eq, ranged⟩)

private theorem free_of {c : SiteCode} {pt : SourcePt} {ctl : Control SourcePt} (h : Turn c pt ctl)
    (other : ∀ q, ctl ≠ .goto q) : Free ctl := by
  rcases h with free | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq, _⟩
  · exact free
  · exact (other _ eq).elim
  · exact (other _ eq).elim

private theorem free_next {ctl : Control SourcePt} (h : Free ctl) {n : SourcePt}
    (mem : n ∈ ctl.continuations) : ¬ Holds n := by
  cases ctl <;> first
    | (cases mem; done)
    | (obtain rfl := List.mem_singleton.mp mem
       first
         | exact h
         | exact h.1)

/-! ## The frames -/

/-- A frame can hold launch arguments only at the head of its strand. A
running strand there owes no release. -/
structure Clear (x : Strand SourcePt) : Prop where
  below : ∀ f ∈ x.frames.tail, ¬ Holds f.point
  next : ∀ n, next? x.mode = some n → ¬ Holds n
  empty : x.mode = .run → ∀ f fs, x.frames = f :: fs → Holds f.point → x.pending = []

/-- This strand has just executed the row that reached launch arguments. -/
def Saved (code : Started SiteCode) (s : Store) (x t : Strand SourcePt) : Prop :=
  ∃ f fs store events q, x.frames = f :: fs ∧ t.frames = { f with point := q } :: fs ∧
    execRow x.reach (Code.rowAt code f.point f.act) s [] = .ok store events (.goto q) ∧
    x.pending = [] ∧ x.mode = .run

private def Step (code : Started SiteCode) (s : Store) (x t : Strand SourcePt) : Prop :=
  Clear t ∧ (t.mode = .run → ∀ g gs, t.frames = g :: gs → Holds g.point → Saved code s x t)

private theorem quiet_step {code : Started SiteCode} {s : Store} {x t : Strand SourcePt}
    (below : ∀ f ∈ t.frames.tail, ¬ Holds f.point) (next : ∀ n, next? t.mode = some n → ¬ Holds n)
    (head : t.mode = .run → ∀ g gs, t.frames = g :: gs → ¬ Holds g.point) : Step code s x t :=
  ⟨⟨below, next, fun run g gs eq there => (head run g gs eq there).elim⟩,
    fun run g gs eq there => (head run g gs eq there).elim⟩

private theorem wait_moves {code : Started SiteCode} {new : ActId → Prop} {fs gs : List (Frame SourcePt)}
    {md md' : Mode SourcePt} (h : Move code new fs md gs md') (waits : md ≠ .run)
    (below : ∀ f ∈ fs.tail, ¬ Holds f.point) (next : ∀ n, next? md = some n → ¬ Holds n) :
    (∀ f ∈ gs.tail, ¬ Holds f.point) ∧ (∀ n, next? md' = some n → ¬ Holds n) ∧
      (md' = .run → ∀ g rest, gs = g :: rest → ¬ Holds g.point) := by
  cases h with
  | still same _ _ =>
    refine ⟨below, fun n h => next n (same.symm.trans h), fun run => ?_⟩
    subst run
    cases md with
    | run => exact (waits rfl).elim
    | _ => simp [next?] at same
  | leave on =>
    refine ⟨below, fun n h => by simp [next?] at h, fun _ g rest eq => ?_⟩
    cases eq
    exact next _ on
  | leaveNone =>
    exact ⟨below, fun n h => by simp [next?] at h, fun _ g rest eq => by cases eq⟩
  | _ => exact (waits rfl).elim

private theorem row_moves {new : ActId → Prop} {ctl : Control SourcePt} {f : Frame SourcePt}
    {fs gs : List (Frame SourcePt)} {md : Mode SourcePt} (h : RowMove new ctl f fs gs md) (free : Free ctl)
    (below : ∀ g ∈ fs, ¬ Holds g.point) :
    (∀ f ∈ gs.tail, ¬ Holds f.point) ∧ (∀ n, next? md = some n → ¬ Holds n) ∧
      (md = .run → ∀ g rest, gs = g :: rest → ¬ Holds g.point) := by
  cases h with
  | next mem _ =>
    refine ⟨below, fun n h => by simp [next?] at h, fun _ g rest eq => ?_⟩
    cases eq
    exact free_next free mem
  | enter mem goes _ _ _ _ =>
    refine ⟨below, fun n h => ?_, fun run => ?_⟩
    · cases goes.symm.trans h
      exact free_next free mem
    · subst run
      simp [next?] at goes
  | call eq _ =>
    subst eq
    refine ⟨fun g hg => ?_, fun n h => by simp [next?] at h, fun _ g rest eq => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | old
      · exact free.1
      · exact below g old
    · cases eq
      exact free.2
  | @inOrder _ _ n new_ eq all =>
    subst eq
    have every : ∀ g ∈ new_ ++ { f with point := n } :: fs, ¬ Holds g.point := fun g hg => by
      rcases List.mem_append.mp hg with added | old
      · obtain ⟨e, he, same⟩ := List.mem_map.mp (all g added).1
        rw [← same]
        exact free.2 e he
      · rcases List.mem_cons.mp old with rfl | old
        · exact free.1
        · exact below g old
    exact ⟨fun g hg => every g (List.mem_of_mem_tail hg), fun n h => by simp [next?] at h,
      fun _ g rest eq => every g (by rw [eq]; exact List.mem_cons_self)⟩
  | ret _ =>
    exact ⟨fun g hg => below g (List.mem_of_mem_tail hg), fun n h => by simp [next?] at h,
      fun _ g rest eq => below g (by rw [eq]; exact List.mem_cons_self)⟩
  | tail eq _ =>
    subst eq
    refine ⟨below, fun n h => by simp [next?] at h, fun _ g rest eq => ?_⟩
    cases eq
    exact free

variable {code : Started SiteCode} {ty : SourceTyping} {env : Env}

private theorem born_step (inputs : CalleeRows.Inputs code ty) {new : ActId → Prop} {s : Store}
    {x t : Strand SourcePt} (good : ∀ f fs, x.frames = f :: fs → code.code.Good f.point)
    (born : Born code new x.frames t) : Step code s x t := by
  obtain ⟨run, f, rest, g, stack, only, _, _, origin⟩ := born
  have head : ¬ Holds g.point := by
    rcases origin with ⟨_, _, _, _, _, ends, eq, _⟩ | ⟨_, _, _, ends, mem, _⟩
    · obtain ⟨_, _, _, _, row⟩ := ends
      rw [eq]
      exact (free_of (of_row inputs (good f rest stack) row) fun _ bad => by cases bad).2
    · obtain ⟨_, _, _, _, row⟩ := ends
      obtain ⟨e, he, same⟩ := List.mem_map.mp mem
      rw [← same]
      exact (free_of (of_row inputs (good f rest stack) row) fun _ bad => by cases bad).2 e he
  refine quiet_step ?_ ?_ ?_
  · rw [only]
    intro f hf
    simp at hf
  · rw [run]
    intro n h
    simp [next?] at h
  · intro _ h hs eq
    rw [only] at eq
    cases eq
    exact head

/-- A strand's own turn, before it is committed. -/
private theorem own_turn (inputs : CalleeRows.Inputs code ty) {m n : Machine SourcePt} {s : StrandId}
    {x t : Strand SourcePt} {es : List Effect} (look : m.strand? s = some x)
    (good : ∀ f fs, x.frames = f :: fs → code.code.Good f.point) (tidy : Clear x)
    (raw : stepStrand code env m s = .next n es) (mem : t ∈ n.strands) :
    t ∈ m.strands ∨ Step code m.store x t := by
  obtain ⟨going, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans look')
  cases owes : x.pending with
  | cons job rest =>
    rw [stepStrand_pending going look active room owes] at raw
    have head : x.mode = .run → ∀ f fs, x.frames = f :: fs → ¬ Holds f.point := fun run f fs eq there => by
      have none_ := tidy.empty run f fs eq there
      rw [owes] at none_
      cases none_
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
    all_goals
      rw [e] at mem
      rcases out_set mem with rfl | old
      · exact .inr (quiet_step tidy.below tidy.next head)
      · exact .inl old
  | nil =>
    by_cases run : x.mode = .run
    · rw [stepStrand_row going look active room owes run] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      rename_i f fs frames
      have frames : x.frames = f :: fs := frames
      split at raw
      · cases raw
      rename_i store events ctl ran
      have ran : execRow x.reach (Code.rowAt code f.point f.act) m.store [] = .ok store events ctl := ran
      have below : ∀ g ∈ fs, ¬ Holds g.point := by
        have h := tidy.below
        rw [frames] at h
        exact h
      have turn := of_row inputs (good f fs frames) ran
      by_cases goes : ∃ q, ctl = .goto q
      · obtain ⟨q, rfl⟩ := goes
        have e := Strands.goto_strands raw
        rw [e] at mem
        rcases out_set mem with rfl | old
        · refine .inr ⟨⟨below, ?_, fun _ _ _ _ _ => owes⟩, fun _ _ _ _ _ =>
            ⟨f, fs, store, events, q, frames, rfl, ran, owes, run⟩⟩
          intro n h
          change next? x.mode = some n at h
          rw [run] at h
          simp [next?] at h
        · rw [Machine.noteClaims_strands, Machine.emit_strands] at old
          exact .inl old
      · have free := free_of turn fun q eq => goes ⟨q, eq⟩
        let advanced := { x with steps := x.steps + 1 }
        let boundary := windowBoundary code m.store store advanced f fs ctl
        rcases control_ran (c := code) (st := windowStrand advanced fs ctl boundary) (new := fun _ => True)
          frames run ⟨_, _, _, _, ran⟩ (fun _ _ => True.intro) raw t mem with old | ⟨moved, _⟩ | ⟨born, _⟩
        · rw [Machine.noteClaims_strands, Machine.emit_strands] at old
          exact .inl old
        · obtain ⟨a, b, c⟩ := row_moves moved free below
          exact .inr (quiet_step a b c)
        · exact .inr (born_step inputs good born)
    · rcases strand_moves (new := fun _ => False) look (fun _ _ _ _ h => run h) raw t mem with
        old | ⟨moved, _⟩ | born
      · exact .inl old
      · obtain ⟨a, b, c⟩ := wait_moves moved run tidy.below tidy.next
        exact .inr (quiet_step a b c)
      · exact .inr (born_step inputs good born)

private theorem host_turn {m n : Machine SourcePt} {s : StrandId}
    (tidy : ∀ x ∈ m.strands, Clear x) (step : stepAt code env m (.host s) = some n) :
    ∀ t ∈ n.strands, Clear t := by
  obtain ⟨x, _, _, _, _, _, _, _, here, _⟩ := StepQueue.host_shape step
  have old := tidy x (List.mem_of_find?_eq_some here)
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  rw [here] at step
  dsimp only at step
  split at step <;> try contradiction
  rename_i mode
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i u made
  cases step
  have same : u.strands = m.strands := by
    simp only [produce] at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => cases made
    | ok u' =>
      cases made
      show u'.strands = m.strands
      rw [writePairs_strands hpairs, Machine.emit_strands]
  intro t ht
  rcases FrameStep.setStrand_mem ht with rfl | was
  · refine ⟨old.below, fun n h => old.next n ?_, fun run => by cases run⟩
    rw [mode]
    exact h
  · rw [same] at was
    exact tidy t was

/-- At every machine of the run only a head can hold launch arguments. -/
theorem clearAt (inputs : CalleeRows.Inputs code ty) {ms : Nat → Machine SourcePt} {p : Nat}
    (run : RunTo code env ms p) : ∀ i, i ≤ p → ∀ x ∈ (ms i).strands, Clear x := by
  intro i
  induction i with
  | zero =>
    intro _ x mem
    rw [run.1] at mem
    change x ∈ [{ id := [], frames := [{ point := Code.entry code, act := code.start.act, origin := [] }] }] at mem
    rw [List.mem_singleton.mp mem]
    exact ⟨fun f hf => by simp at hf, fun n h => by simp [next?] at h, fun _ _ _ _ _ => rfl⟩
  | succ i ih =>
    intro le t mem
    have tidy := ih (Nat.le_of_succ_le le)
    obtain ⟨source, step⟩ := run.2 i le
    cases source with
    | strand s =>
      obtain ⟨u, es, raw⟩ := stepBy_next step
      rw [ReplaySteps.commitOf step raw] at mem
      obtain ⟨_, ⟨x, look, _⟩, _⟩ := stepStrand_next_shape raw
      obtain ⟨_, _, stack, _⟩ := inputs.alignedAt run (Nat.le_of_succ_le le) _ _ look
      have chain := stack.chain
      rcases own_turn inputs look (fun f fs eq => by rw [eq] at chain; exact chain.1)
        (tidy x (List.mem_of_find?_eq_some look)) raw mem with old | ⟨next, _⟩
      · exact tidy t old
      · exact next
    | host s => exact host_turn tidy step t mem
    | terminate =>
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      rw [← Option.some.inj step] at mem
      exact tidy t mem

/-! ## The store -/

private inductive Reads : Row SourcePt → Prop
  | read (p : Place) (k : Held → Row SourcePt) : (∀ h, Reads (k h)) → Reads (.read p k)
  | outside (why : String) : Reads (.outside why)
  | finish (ctl : Control SourcePt) : Reads (.finish ctl)

private theorem Reads.store {row : Row SourcePt} (h : Reads row) {r : StrandReach} {s t : Store} :
    ∀ {before after : List RowEvent} {ctl : Control SourcePt},
      execRow r row s before = .ok t after ctl → t = s := by
  induction h with
  | read p k _ ih =>
    intro before after ctl ran
    simp only [execRow] at ran
    split at ran
    · exact ih _ ran
    · cases ran
  | outside => intro _ _ _ ran; simp [execRow] at ran
  | finish => intro _ _ _ ran; simp only [execRow] at ran; cases ran; rfl

/-- And it records nothing but reads. -/
private theorem Reads.events {row : Row SourcePt} (h : Reads row) {r : StrandReach} {s t : Store} :
    ∀ {before after : List RowEvent} {ctl : Control SourcePt},
      execRow r row s before = .ok t after ctl → ∀ e ∈ after, e ∈ before ∨ ∃ a v, e = .access a v := by
  induction h with
  | read p k _ ih =>
    intro before after ctl ran e mem
    simp only [execRow] at ran
    split at ran
    · rcases ih _ ran e mem with old | new
      · rcases List.mem_append.mp old with earlier | here
        · exact .inl earlier
        · exact .inr ⟨_, _, List.mem_singleton.mp here⟩
      · exact .inr new
    · cases ran
  | outside => intro _ _ _ ran; simp [execRow] at ran
  | finish => intro _ _ _ ran e mem; simp only [execRow] at ran; cases ran; exact .inl mem

private theorem reads_refs {home : String → ActId} {k : List (String × Held) → Row SourcePt}
    (rest : ∀ refs, Reads (k refs)) :
    ∀ (names : List String) (seen : List (String × Held)), Reads (readRefs home names seen k)
  | [], seen => rest seen
  | _ :: names, _ => .read _ _ fun _ => reads_refs rest names _

private theorem reads_member (w : MemberAt) (own : ActId) {row : Row SourcePt} (h : Reads row) :
    Reads (w.row own row) := by
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | outside => exact .outside _
  | finish ctl =>
    cases ctl
    case tail => exact .outside _
    all_goals exact .finish _

private theorem reads_header (f : SourceFn) (pt : SourcePt) (act : ActId) : Reads (loopHeaderRow f pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .read _ _ fun _ => .read _ _ fun _ => ?_
    split
    · split
      · exact reads_refs (fun _ => .finish _) _ _
      · exact .finish _
    · exact .outside _

/-- A run that has not read its references reads them all in one row. -/
private theorem site_reads {prm : RowParams} {src : Source} {s : SourceSite} {pt : SourcePt} {act : ActId}
    (form : s.form = .run) {r : StrandReach} {before after : Store} {events : List RowEvent} {q : SourcePt}
    (ran : execRow r (siteRow prm src s pt act) before [] = .ok after events (.goto q)) :
    ∃ names, siteRow prm src s pt act = readRefs (homeIn pt.inside act) names [] fun refs =>
      .finish (.goto { pt with caller := some (.launch none refs pt.inside) }) := by
  unfold siteRow at ran ⊢
  split at ran
  · simp [execRow] at ran
  · rename_i f found
    simp only [form] at ran
    simp only [form]
    split at ran
    · split at ran
      · simp [execRow] at ran
      · split at ran <;> simp [execRow] at ran
    · rename_i unread
      exact ⟨usedRefs f s.positions, ite_eq_right unread⟩

/-! ## The starter -/

variable {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- The exact row before a launch with saved arguments. It ran in the
frame that launches, in the store its reads left as it was. -/
theorem savedBy (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run) :
    ∃ n : Fin j, ∃ parent frame fs events,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      parent.pending = [] ∧ parent.mode = .run ∧ stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧
      (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) ∧ frame.act = g.act ∧
      code.code.Good frame.point ∧ Turn code.code frame.point (.goto g.point) ∧ Holds g.point ∧
      ∃ store, execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
        .ok store events (.goto g.point) := by
  obtain ⟨n, parent, frame, fs, look, stack, step, count, stable, _⟩ := starterTurn inputs run L need
  obtain ⟨_, _, _, ready⟩ := L.running
  have there : Holds g.point := by
    cases role : g.point.caller with
    | none =>
      rcases need with h | ⟨site, atSite, loop⟩
      · exact (h (by simp [SourcePt.refs, role])).elim
      · have found := List.find?_some atSite
        cases form : site.form <;> simp [form, role] at found <;> exact (loop form).elim
    | some c =>
      cases c with
      | launch range refs inside => exact ⟨range, refs, inside, role⟩
      | call _ | member _ =>
        rcases need with h | ⟨site, atSite, loop⟩
        · exact (h (by simp [SourcePt.refs, role])).elim
        · have found := List.find?_some atSite
          cases form : site.form <;> simp [form, role] at found <;> exact (loop form).elim
  have le := Nat.le_of_lt (Nat.lt_trans n.isLt L.begins.lt)
  have now : (ms (n.val+1)).strand? st.id = some st := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt n.isLt) with lt | eq
    · exact stable _ (Nat.lt_succ_self _) lt
    · rw [show n.val + 1 = j from eq]
      exact ready.lookup
  obtain ⟨u, effects, raw⟩ := stepBy_next step
  have mem := List.mem_of_find?_eq_some now
  rw [ReplaySteps.commitOf step raw] at mem
  obtain ⟨_, _, line, _⟩ := inputs.alignedAt run le _ _ look
  have chain := line.chain
  have good : ∀ f fs, parent.frames = f :: fs → code.code.Good f.point := fun f fs eq => by
    rw [eq] at chain
    exact chain.1
  refine ⟨n, parent, frame, fs, ?_⟩
  rcases own_turn inputs look good (clearAt inputs run _ le parent (List.mem_of_find?_eq_some look)) raw mem
    with old | ⟨_, saved⟩
  · have same := (strand?_of_nodup (strandIds_nodup (run.started le)) old).symm.trans look
    have same := congrArg Strand.steps (Option.some.inj same)
    omega
  · obtain ⟨f, rest, store, events, dest, frames, after, ran, idle, mode⟩ := saved ready.mode _ _ ready.frames there
    have same := (List.cons.inj (frames.symm.trans stack)).1
    have eq := (List.cons.inj (ready.frames.symm.trans after)).1
    have point : g.point = dest := by rw [eq]
    rw [same, ← point] at ran
    exact ⟨events, look, stack, idle, mode, step, stable, by rw [eq, same], good frame fs stack, of_row inputs (good frame fs stack) ran,
      there, store, ran⟩

/-- A counted launch follows the guard of its own loop. This is the turn
that `guardInput` reads. No sequential back edge is involved. -/
theorem guardBefore (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) {site : SourceSite}
    (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run) :
    ∃ n : Fin j, ∃ parent frame fs events,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      parent.pending = [] ∧ parent.mode = .run ∧ stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧
      (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) ∧ frame.act = g.act ∧
      frame.point.fn = site.fn ∧ frame.point.pos = site.first ∧ frame.point.phase = 2 ∧
      (frame.point.caller = none ∨ ∃ w, frame.point.caller = some (.member w) ∧
        code.code.hasMember w = true ∧ w.region.isPrefixOf frame.point.pos = true) ∧
      execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
        .ok (ms n.val).store events (.goto g.point) := by
  obtain ⟨n, parent, frame, fs, events, look, stack, idle, mode, step, stable, own, _, turn, ⟨bounds, refs, inside, role⟩,
    store, ran⟩ := savedBy inputs run L (.inr ⟨site, atSite, loop⟩)
  have found := List.find?_some atSite
  rcases turn with free | ⟨_, _, _, refs', eq⟩ | ⟨phase, isLoop, place, dest, eq, ranged⟩
  · exact (free ⟨bounds, refs, inside, role⟩).elim
  · injection eq with eq
    have caller := congrArg SourcePt.caller eq
    cases form : site.form <;> simp [form, caller] at found <;> exact (loop form).elim
  · cases eq
    obtain ⟨fn, pos, _⟩ := ranged _ _ _ role
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    have body : ∃ f, code.code.base.source.fn? frame.point.fn = some f := by
      obtain ⟨s, here, ⟨f, known, _⟩, _⟩ := sourceLaunchRow L
      cases Option.some.inj (atSite.symm.trans here)
      exact ⟨f, by rw [← fn, ← found.1.1]; exact known⟩
    obtain ⟨f, known⟩ := body
    have valid : frame.point.caller = none ∨
        ∃ w, frame.point.caller = some (.member w) ∧ code.code.hasMember w = true := by
      rcases place with plain | ⟨w, member, has, _⟩
      · exact .inl plain
      · exact .inr ⟨w, member, has⟩
    have row := (DescribeProof.Loop.atHeader (b := code) (g := frame) valid (.inl phase) known isLoop).2
    rw [ite_eq_left phase] at row
    have kept : store = (ms n.val).store := by
      rw [row] at ran
      refine Reads.store ?_ ran
      cases frame.point.inside with
      | none => exact reads_header _ _ _
      | some w => exact reads_member w _ (reads_header _ _ _)
    subst kept
    exact ⟨n, parent, frame, fs, events, look, stack, idle, mode, step, stable, own, by rw [← fn, ← found.1.1],
      by rw [← pos, ← found.1.2], phase, place, ran⟩

/-- The row that saved the references reads and writes nothing, so it binds
nothing either. -/
theorem savedRow (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) (need : g.point.refs ≠ []) :
    ∃ n : Fin j, ∃ parent frame fs events,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      parent.pending = [] ∧ parent.mode = .run ∧ stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧
      (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) ∧ frame.act = g.act ∧
      execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
        .ok (ms n.val).store events (.goto g.point) ∧
      ∀ e ∈ events, ∃ a v, e = .access a v := by
  obtain ⟨n, parent, frame, fs, events, look, stack, idle, mode, step, stable, own, _, turn,
    ⟨bounds, refs, inside, role⟩, store, ran⟩ := savedBy inputs run L (.inl need)
  suffices only : Reads (Code.rowAt code frame.point frame.act : Row SourcePt) by
    have kept := only.store ran
    subst kept
    exact ⟨n, parent, frame, fs, events, look, stack, idle, mode, step, stable, own, ran,
      fun e mem => (only.events ran e mem).resolve_left List.not_mem_nil⟩
  rcases turn with free | ⟨s, here, isRun, _, _⟩ | ⟨phase, isLoop, place, dest, eq, ranged⟩
  · exact (free ⟨bounds, refs, inside, role⟩).elim
  · have rowEq : (Code.rowAt code frame.point frame.act : Row SourcePt) =
        siteRow code.code.base.params code.code.base.source s frame.point frame.act := by
      change code.code.rowAt frame.point frame.act = _
      simp only [SiteCode.rowAt, here]
    rw [rowEq] at ran ⊢
    obtain ⟨names, reads⟩ := site_reads isRun ran
    rw [reads]
    exact reads_refs (fun _ => .finish _) _ _
  · cases eq
    obtain ⟨fn, _, _⟩ := ranged _ _ _ role
    obtain ⟨s, here, ⟨f, known, _⟩, _⟩ := sourceLaunchRow L
    have found := List.find?_some here
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    have body : code.code.base.source.fn? frame.point.fn = some f := by
      rw [← fn, ← found.1.1]
      exact known
    have valid : frame.point.caller = none ∨
        ∃ w, frame.point.caller = some (.member w) ∧ code.code.hasMember w = true := by
      rcases place with plain | ⟨w, member, has, _⟩
      · exact .inl plain
      · exact .inr ⟨w, member, has⟩
    have row := (DescribeProof.Loop.atHeader (b := code) (g := frame) valid (.inl phase) body isLoop).2
    rw [ite_eq_left phase] at row
    rw [row]
    cases frame.point.inside with
    | none => exact reads_header _ _ _
    | some w => exact reads_member w _ (reads_header _ _ _)

/-- The references of a run were read in the row that reached its launch
point. Without references nothing had to be read. -/
theorem runPreparation (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) {site : SourceSite}
    (atSite : code.code.siteAt g.point = some site) (form : site.form = .run) :
    Preparation code env ms j st g := by
  intro x v mem
  have need : g.point.refs ≠ [] := fun eq => by rw [eq] at mem; cases mem
  obtain ⟨n, parent, frame, fs, events, look, stack, _, _, step, stable, own, _, turn, ⟨bounds, refs, inside, role⟩,
    store, ran⟩ := savedBy inputs run L (.inl need)
  rcases turn with free | ⟨s, here, isRun, _, _⟩ | ⟨_, _, _, dest, eq, ranged⟩
  · exact (free ⟨bounds, refs, inside, role⟩).elim
  · have rowEq : (Code.rowAt code frame.point frame.act : Row SourcePt) =
        siteRow code.code.base.params code.code.base.source s frame.point frame.act := by
      change code.code.rowAt frame.point frame.act = _
      simp only [SiteCode.rowAt, here]
    rw [rowEq] at ran
    obtain ⟨names, reads⟩ := site_reads isRun ran
    rw [reads] at ran
    have kept := Reads.store (reads_refs (fun _ => .finish _) _ _) ran
    subst kept
    obtain ⟨a, z, whole⟩ := reachedWholeBinding
      (run.started (Nat.le_of_lt (Nat.lt_trans n.isLt L.begins.lt))) look
      (homeIn frame.point.inside frame.act x) x
    refine ⟨n.val, .binding a z, parent, frame, fs, homeIn frame.point.inside frame.act, names, [], events,
      fun refs => { frame.point with caller := some (.launch none refs frame.point.inside) },
      n.isLt, look, step, stable, stack, fun _ => by rw [own], ?_, ran, fun refs => ⟨none, frame.point.inside, rfl⟩, whole, mem⟩
    rw [rowEq, reads]
    exact .entry
  · cases eq
    obtain ⟨_, _, range⟩ := ranged _ _ _ role
    have found := List.find?_some atSite
    cases bounds with
    | none => cases range
    | some _ => simp [form, role] at found

#print axioms clearAt
#print axioms guardBefore
#print axioms savedRow
#print axioms runPreparation
end Kernel.MemberEntry.SavedTurn

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
  {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- What the row before a loop's launch gives of its header, from the types of
the rows the starter ran. -/
theorem starterHeader
    (w : Witness R) {ty : SourceTyping}
    (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (tables : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
      (R.functions src) (R.layout src).site)
    (typed : StarterRows w src (R.started src start received) env ms j st) :
    ∀ s, (R.code src).siteAt g.point = some s → s.form ≠ .run →
      HeaderInput (R.started src start received) env ms j st g ∧
        Preparation (R.started src start received) env ms j st g ∧
        ∀ fn, (R.source src).fn? s.fn = some fn → g.point.refs.map Prod.fst ⊆ usedRefs fn [s.first] := by
  intro s here loop
  obtain ⟨s', atSite, ⟨fn, found, made⟩, _⟩ := sourceLaunchRow L
  have eq := Option.some.inj (atSite.symm.trans here)
  subst s
  have pos : ∃ pi, posInfo fn s'.first = some pi := by
    cases form : s'.form with
    | run => exact (loop form).elim
    | loop | certified =>
      rw [form] at made
      obtain ⟨pi, info, _⟩ := made
      exact ⟨pi, info⟩
  obtain ⟨pi, info⟩ := pos
  obtain ⟨n, parent, frame, fs, _, look, stack, idle, mode, step, stable, own, name, at_, phase, role, ran⟩ :=
    SavedTurn.guardBefore inputs run L atSite loop
  have info' : posInfo fn frame.point.pos = some pi := by rw [at_]; exact info
  have valid : frame.point.caller = none ∨
      ∃ w, frame.point.caller = some (.member w) ∧ (R.code src).hasMember w = true := by
    rcases role with plain | ⟨v, member, has, _⟩
    · exact .inl plain
    · exact .inr ⟨v, member, has⟩
  have body : (R.code src).base.source.fn? frame.point.fn = some fn := by rw [name]; exact found
  have isLoop : (R.code src).isLoop frame.point.fn frame.point.pos = true :=
    List.any_eq_true.mpr ⟨s', List.mem_of_find?_eq_some atSite, by simp [name, at_, loop]⟩
  obtain ⟨_, _, _, _, row⟩ := headerRowAt (code := R.started src start received) info' valid phase body isLoop
  obtain ⟨low, high⟩ := (typed n.val n.isLt parent frame fs look stack idle mode step).header tables info' valid
    phase body isLoop row ran
  rw [at_] at low high
  obtain ⟨input, _, listed, prep⟩ := guardInput atSite loop found info look stack own step name at_ phase role ran low high
  refine ⟨input, prep p run L.begins.lt stable, fun fn' known => ?_⟩
  cases Option.some.inj (found.symm.trans known)
  exact listed

/-- Each reference saved for the members was read by an earlier row of the
starter. -/
theorem starterPreparation
    (w : Witness R) {ty : SourceTyping}
    (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (tables : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
      (R.functions src) (R.layout src).site)
    (typed : StarterRows w src (R.started src start received) env ms j st) :
    Preparation (R.started src start received) env ms j st g := by
  obtain ⟨s, here, _⟩ := sourceLaunchRow L
  by_cases form : s.form = .run
  · exact SavedTurn.runPreparation inputs run L here form
  · exact (starterHeader w inputs run L tables typed s here form).2.1

/-- The strict history supplies the saved reads and the header. Of
`StarterHistory` only the types of the starter's earlier rows and what a used
reference selects at the launch are still asked for. -/
theorem starterHistory (w : Witness R) {ty : SourceTyping}
    (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (reads : R.Reads src) (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (tables : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
      (R.functions src) (R.layout src).site)
    (typed : StarterRows w src (R.started src start received) env ms j st)
    (trail : ∀ x v prior rest, g.point.refs = prior ++ (x,v)::rest → x ∉ rest.map Prod.fst →
      ∀ c a place, Uses w src (es[k.index]'L.index).1 c a place x → ∀ ts, v.targets = some ts →
      ∃ root i, (ms j).store.rootExists root = true ∧ Selected root ts v.support i (ms j).trace ∧
        ∀ n r, ReadAt (R.started src start received) env ms j st g x v n r →
          Sourced w src (R.started src start received) env ms root x v ts i n r) :
    StarterHistory w src start received L := by
  have header := starterHeader w inputs run L tables typed
  have fresh : ∀ s, (R.code src).siteAt g.point = some s → s.form ≠ .run →
      ∀ fn pi, (R.source src).fn? s.fn = some fn → posInfo fn s.first = some pi →
        (loopBinder pi.stmt s.first).startsWith copyPrefix = false ∧
        loopBinder pi.stmt s.first ∉
          ((loopMember s.fn fn g.point.inside g.act s.first pi (g.point.refs.map (·.1))).inputs ++
            g.point.refs).map Prod.fst := by
    intro s here loop fn pi found info
    obtain ⟨fn', known, _, sound⟩ := inputs.formed s (List.mem_of_find?_eq_some here)
    cases Option.some.inj (known.symm.trans found)
    have prod : pi.stmt.prod = "for_stmt" := by
      cases kind : s.form with
      | run => exact (loop kind).elim
      | loop | certified =>
        simp only [kind] at sound
        obtain ⟨pi', there, prod, _⟩ := sound
        cases Option.some.inj (there.symm.trans info)
        exact prod
    exact binderSeparate reads names found info prod g.point.inside g.act ((header s here loop).2.2 fn found)
  refine ⟨fun need => ?_, fun s here loop => (header s here loop).1, fresh, trail⟩
  have prep := starterPreparation w inputs run L tables typed
  obtain ⟨⟨x, v⟩, rest, refs⟩ := List.exists_cons_of_ne_nil need
  obtain ⟨n, r, read⟩ := prep x v (by rw [refs]; exact List.mem_cons_self)
  exact ⟨x, v, n, r, read⟩

#print axioms starterHistory
end Kernel.MemberEntry
