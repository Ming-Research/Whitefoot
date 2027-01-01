module

public import Whitefoot.ConcurrencyProof.MemberParents
public import Whitefoot.ConcurrencyProof.MemberRowControl
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.MemberTakes
public import Whitefoot.ConcurrencyProof.ReplayAdvance
public import Whitefoot.ConcurrencyProof.ReplayPlaces
public import Whitefoot.ConcurrencyProof.ReplayKeep
public import Whitefoot.ConcurrencyProof.MemberRowRun

/-! # A member's row in the actual run (#1124)

`memberRowTransfers`: where the actual strand owes no step, the next step of a
member is the step the isolated run takes at the same position. The isolated
row is defined (`MemberFacts.obligations`). The two stores agree at every
place it accesses, and on whether that place is a map's entry
(`MemberParents.agreesNeeded`), so the actual row runs, to the same control
and with the same edits (`MemberRowRun.rowRuns`), and so does the control
(`MemberRowControl.controlRuns`).

Where the control is no taken overlap site, both runs take the same step and
the position goes on (`goesOn`): the records have the same frames, the counts
of the member's origins stay the same, and each release the control owes is of
a place the strand may consume, so it is the program's in both runs. Where the
site is taken the actual starter waits (`launched`), and the isolated run
stays before its row until the join.

The step is defined before its turn is asked about: only what the step leaves
is stated for a step in turn.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's comparison.
-/

@[expose] public section


namespace Kernel
namespace MemberRows

open MemberEdits (Edited)
open MemberRowControl (Logs Shown Sides)
open ReplaySteps (rowMachine)

/-! ## What a row leaves -/

section
variable {P : Type} {m : Machine P} {s : StrandId} {store : Store} {evs : List RowEvent}

/-- A row keeps each object's life and its handles. -/
theorem rowObject (stamp : WindowStamp) {o : ObjId} {ob : Obj} (look : m.obj? o = some ob) :
    ∃ ob', (m.afterStampedRow s store evs stamp).obj? o = some ob' ∧ ob'.live = ob.live ∧
      ob'.handles = ob.handles := by
  rw [Machine.afterStampedRow_eq]
  have h := ReplayKeep.claims_life (RowEvent.accesses evs)
    (({ m with store } : Machine P).emit s (stamp.kinds evs)) o
  rw [HeldLive.obj?_emit] at h
  have here : ({ m with store } : Machine P).obj? o = some ob := look
  rw [here] at h
  obtain ⟨ob', found, eq⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at eq
  exact ⟨ob', found, eq.2.2, eq.2.1⟩

theorem rowLogs {stamp : WindowStamp} (record : m.record = true) : Logs m (m.afterStampedRow s store evs stamp) := by
  rw [Machine.afterStampedRow_eq]
  refine ⟨by rw [Machine.noteClaims_record, Machine.emit_record], ?_⟩
  exact ⟨_, (congrArg Array.toList (PlaceFrame.trace_note _ _)).trans
    (PlaceFrame.emit_trace { m with store } s _ record)⟩

/-- A place whose write the strand is admitted needs no handle. -/
theorem writeStorage {n : Machine P} {t : Strand P} {p : Place}
    (admits : ({ kind := .write, place := p } : Access).admitted t.writes = true) :
    MemberStorage n t p := by
  unfold MemberStorage
  cases root : p.root with
  | state o => exact ReplayPlaces.writesHeld (by simpa [Access.admitted, root] using admits)
  | frozen o => simp [Access.admitted, root] at admits
  | word o => simp [Access.admitted, root] at admits
  | _ => trivial

/-- The relation of the two records after steps that keep what both reach. -/
theorem controlAfter {m n u v : Machine P} {st t s' t' : Strand P} (h : MemberControl m n st t)
    (frames : s'.frames = t'.frames) (completed : s'.completed = t'.completed)
    (reachS : s'.reach = st.reach) (reachT : t'.reach = t.reach)
    (pending : s'.pending = t'.pending)
    (owedS : ∀ p ∈ s'.pending, p.programPlace u = true)
    (owedT : ∀ p ∈ t'.pending, p.programPlace v = true)
    (modeS : s'.mode = st.mode) (modeT : t'.mode = t.mode) (idS : s'.id = st.id) (idT : t'.id = t.id)
    (memberS : s'.member = st.member) (memberT : t'.member = t.member)
    (toS : s'.resultTo = st.resultTo) (toT : t'.resultTo = t.resultTo) : MemberControl u v s' t' := by
  obtain ⟨_, _, reach, _, _, runS, runT, id, mS, mT, rS, rT⟩ := h
  refine ⟨frames, completed, reachS.trans (reach.trans reachT.symm), ?_, ?_, modeS.trans runS,
    modeT.trans runT, idS.trans (id.trans idT.symm), memberS.trans mS, memberT.trans mT, toS.trans rS,
    toT.trans rT⟩
  · rw [List.filter_eq_self.mpr owedS, List.filter_eq_self.mpr owedT, pending]
  · intro p hp
    cases list : t'.pending with
    | nil => rw [list] at hp; cases hp
    | cons x xs =>
      rw [list] at hp
      obtain rfl : x = p := by simpa using hp
      exact owedT x (by rw [list]; exact List.mem_cons_self)

/-- An actual strand that owes nothing leaves the isolated one owing nothing. -/
theorem idle {m n : Machine P} {st t : Strand P} (h : MemberControl m n st t)
    (empty : st.pending = []) : t.pending = [] := by
  obtain ⟨_, _, _, queue, head, _⟩ := h
  cases list : t.pending with
  | nil => rfl
  | cons p rest =>
    have keep := head p (by simp [list])
    simp [empty, list, keep] at queue

end

/-- What the row of a member is and leaves, in both runs. -/
structure Both {C P : Type} [Code C P] (c : C) (m n : Machine P) (y : StrandId) (st t : Strand P)
    (f : Frame P) (fs : List (Frame P)) (a' b' : Store) (evs : List RowEvent) (ctl : Control P) : Prop where
  lookS : m.strand? y = some st
  lookT : n.strand? y = some t
  control : MemberControl m n st t
  active : st.completed = false
  emptyS : st.pending = []
  emptyT : t.pending = []
  framesS : st.frames = f :: fs
  framesT : t.frames = f :: fs
  rowS : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok a' evs ctl
  rowT : execRow t.reach (Code.rowAt c f.point f.act) n.store [] = .ok b' evs ctl
  under : y <+: f.origin
  now : ctl.waits = false
  notEnd : ∀ k, ctl ≠ .atomicEnd k
  counts : ∀ o, y <+: o → m.counts o = n.counts o
  named : t.id.isEmpty = false

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {start m n : Machine P} {y : StrandId}
  {k : MemberKey} {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {a' b' : Store}
  {evs : List RowEvent} {ctl : Control P} {u₂ v₂ : Machine P} {e e₂ : List Effect}

/-! ## The position after a step both runs take -/

/-- Both runs took a step with the same edits: the position goes on. -/
theorem advanced (facts : MemberFacts c env J V den T m)
    (pos : MemberPosition c env m y k st start n) (inv : OtherStep.Inv n) (look : n.strand? y = some t)
    {u v : Machine P} (stepM : stepBy c env m y = some u) (stepN : stepBy c env.solo n y = some v)
    {s' t' : Strand P} (lookS : u.strand? y = some s') (lookT : v.strand? y = some t')
    (control : MemberControl u v s' t') (holding : t'.reach.holding = t.reach.holding)
    (counts : ∀ o, y <+: o → u.counts o = v.counts o)
    (edited : Edited m.store n.store u.store v.store) :
    MemberPosition c env u y k s' start v := by
  obtain ⟨before, s, reached, step, path, new, mem, taken⟩ := pos.birth
  obtain ⟨t₀, look₀, _, agree⟩ := pos.control
  obtain rfl := Option.some.inj (look₀.symm.trans look)
  exact ⟨⟨before, s, reached, step, path.tail (s := .strand y) stepM, new, mem, taken⟩,
    ReplayControl.snoc pos.alone trivial stepN, lookS, ReplaySteps.foundId lookS, counts,
    (frameRecords _ _ c env m u (.strand y) facts.reached stepM).ownKey pos.currentKey, t', lookT,
    control, MemberEdits.agreesAfter (OtherStep.Inv.path facts.reached (OtherStep.Inv.start c)) inv
      (.step _ _ _ (.strand y) stepM (.refl _)) (.step _ _ _ (.strand y) stepN (.refl _)) holding
      edited agree⟩

/-- A control that is no taken site: the position goes on. -/
theorem goesOn (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (pos : MemberPosition c env m y k st start n) (inv : OtherStep.Inv n)
    (both : Both c m n y st t f fs a' b' evs ctl) {accs : List Access} {eff : List Effect}
    (ctlS : applyControl env.solo (m.afterStampedRow st.id a' evs (rowStamp c m a' st f fs ctl))
      (windowStrand { st with steps := st.steps + 1 } fs ctl (windowBoundary c m.store a' st f fs ctl)) f fs ctl
      accs eff = .next u₂ e)
    (ctlT : applyControl env.solo (n.afterStampedRow t.id b' evs (rowStamp c n b' t f fs ctl))
      (windowStrand { t with steps := t.steps + 1 } fs ctl (windowBoundary c n.store b' t f fs ctl)) f fs ctl
      accs eff = .next v₂ e₂)
    (stepM : stepBy c env m y = some (commit u₂ e))
    (stepN : stepBy c env.solo n y = some (commit v₂ e₂))
    (edited : Edited m.store n.store u₂.store v₂.store) :
    ∃ s', MemberPosition c env (commit u₂ e) y k s' start (commit v₂ e₂) := by
  have reach : st.reach = t.reach := both.control.2.2.1
  have doneS : st.completed = t.completed := both.control.2.1
  have countsRow : ∀ o, y <+: o →
      (m.afterStampedRow st.id a' evs (rowStamp c m a' st f fs ctl)).counts o = (n.afterStampedRow t.id b' evs (rowStamp c n b' t f fs ctl)).counts o := by
    intro o under
    rw [ReplaySteps.stamped_counts, ReplaySteps.stamped_counts]
    exact both.counts o under
  by_cases isRet : ∃ r, ctl = .ret r
  · obtain ⟨r, rfl⟩ := isRet
    cases fs with
    | cons g gs =>
      obtain ⟨_, strandsS, countsS, _⟩ := ReplayEffects.ret_cons ctlS rfl both.control.2.2.2.2.2.2.2.2.1
      obtain ⟨_, strandsT, countsT, _⟩ := ReplayEffects.ret_cons ctlT rfl both.control.2.2.2.2.2.2.2.2.2.1
      rw [ReplaySteps.stamped_strands] at strandsS strandsT
      have lookS := ReplayAdvance.foundAt e strandsS both.lookS rfl
      have lookT := ReplayAdvance.foundAt e₂ strandsT both.lookT rfl
      refine ⟨_, advanced facts pos inv both.lookT stepM stepN lookS lookT ?_ rfl ?_ edited⟩
      · exact controlAfter both.control rfl doneS rfl rfl (both.emptyS.trans both.emptyT.symm)
          (fun p hp => by
            have hp' : p ∈ st.pending := hp
            rw [both.emptyS] at hp'; cases hp')
          (fun p hp => by
            have hp' : p ∈ t.pending := hp
            rw [both.emptyT] at hp'; cases hp')
          rfl rfl rfl rfl rfl rfl rfl rfl
      · intro o under
        show u₂.counts o = v₂.counts o
        rw [countsS o, countsT o]
        exact countsRow o under
    | nil =>
      have namedS : st.id.isEmpty = false := by
        rw [both.control.2.2.2.2.2.2.2.1]
        exact both.named
      obtain ⟨⟨_, strandsS⟩, countsS, _⟩ :=
        ReplayEffects.ret_last ctlS both.control.2.2.2.2.2.2.2.2.1 namedS
      obtain ⟨⟨_, strandsT⟩, countsT, _⟩ :=
        ReplayEffects.ret_last ctlT both.control.2.2.2.2.2.2.2.2.2.1 both.named
      rw [ReplaySteps.stamped_strands] at strandsS strandsT
      have lookS := ReplayAdvance.foundAt e strandsS both.lookS rfl
      have lookT := ReplayAdvance.foundAt e₂ strandsT both.lookT rfl
      refine ⟨_, advanced facts pos inv both.lookT stepM stepN lookS lookT ?_ rfl ?_ edited⟩
      · exact controlAfter both.control rfl rfl rfl rfl (both.emptyS.trans both.emptyT.symm)
          (fun p hp => by
            have hp' : p ∈ st.pending := hp
            rw [both.emptyS] at hp'; cases hp')
          (fun p hp => by
            have hp' : p ∈ t.pending := hp
            rw [both.emptyT] at hp'; cases hp')
          rfl rfl rfl rfl rfl rfl rfl rfl
      · intro o under
        show u₂.counts o = v₂.counts o
        rw [countsS o, countsT o]
        exact countsRow o under
  · obtain ⟨E, shapeS⟩ := ReplayEffects.controlEffect_some f
      ((m.afterStampedRow st.id a' evs (rowStamp c m a' st f fs ctl)).counts f.origin) both.now both.notEnd (fun r h => isRet ⟨r, h⟩)
    have shapeT : ReplayEffects.controlEffect f ((n.afterStampedRow t.id b' evs (rowStamp c n b' t f fs ctl)).counts f.origin) ctl =
        some E := by
      rw [← countsRow f.origin both.under]
      exact shapeS
    obtain ⟨strandsS, countsS, _, objects, _⟩ :=
      ReplayEffects.local_moves (env := env.solo) (fun _ _ => rfl) shapeS ctlS
    obtain ⟨strandsT, countsT, _, _, _⟩ :=
      ReplayEffects.local_moves (env := env.solo) (fun _ _ => rfl) shapeT ctlT
    rw [ReplaySteps.stamped_strands] at strandsS strandsT
    have lookS := ReplayAdvance.foundAt e strandsS both.lookS rfl
    have lookT := ReplayAdvance.foundAt e₂ strandsT both.lookT rfl
    have liveS : ∀ x ∈ E.rel, ∀ o ∈ st.writes,
        ∃ ob, (commit u₂ e).obj? o = some ob ∧ ob.live = true := by
      intro x hx o held
      have path := Ordinary.onPath facts (Ordinary.advances facts live)
      obtain ⟨ob, found, alive⟩ := (path.point m ⟨facts.reached, .refl _⟩).live st
        (List.mem_of_find?_eq_some both.lookS) both.active o (ReplayPlaces.writesHeld held)
      obtain ⟨ob', found', same, _⟩ := rowObject (s := st.id) (store := a') (evs := evs) (rowStamp c m a' st f fs ctl) found
      refine ⟨ob', ?_, same.trans alive⟩
      show (u₂.objects.find? (·.1 == o)).map (·.2) = some ob'
      rw [objects (List.ne_nil_of_mem hx)]
      exact found'
    have liveT : ∀ o ∈ t.writes,
        ∃ ob, (commit v₂ e₂).obj? o = some ob ∧ ob.live = true := by
      intro o held
      exact soloHeldObjectsLive C P Q c env J V den T m facts live y k start pos.birth _
        (ReplayControl.snoc pos.alone trivial stepN) _ lookT (doneS.symm.trans both.active) o
        (ReplayPlaces.writesHeld held)
    refine ⟨_, advanced facts pos inv both.lookT stepM stepN lookS lookT ?_ rfl ?_ edited⟩
    · refine controlAfter both.control rfl doneS rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
      · show st.pending ++ (E.rel.map fun x => (x.1.redirectBy st.reach.redirect, x.2)).map
            (fun x => Pending.release x.1 x.2) ++ E.drops.map Pending.drop =
          t.pending ++ (E.rel.map fun x => (x.1.redirectBy t.reach.redirect, x.2)).map
            (fun x => Pending.release x.1 x.2) ++ E.drops.map Pending.drop
        rw [both.emptyS, both.emptyT, reach]
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hp with old | rel
          · have old' : p ∈ st.pending := old
            rw [both.emptyS] at old'
            cases old'
          · obtain ⟨_, mem, rfl⟩ := List.mem_map.mp rel
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
            exact MemberEdits.admittedRelease (ReplayEffects.released_admitted shapeS ctlS x hx)
              (liveS x hx)
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          rfl
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_append.mp hp with old | rel
          · have old' : p ∈ t.pending := old
            rw [both.emptyT] at old'
            cases old'
          · obtain ⟨_, mem, rfl⟩ := List.mem_map.mp rel
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
            exact MemberEdits.admittedRelease (ReplayEffects.released_admitted shapeT ctlT x hx) liveT
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          rfl
    · intro o under
      show u₂.counts o = v₂.counts o
      rw [countsS o, countsT o]
      split
      · rfl
      · exact countsRow o under

/-! ## A taken site -/

/-- What a taken launch does to the actual machine. -/
theorem takenMove {u : Machine P} {s : Strand P} {members : List (P × List (String × Held))}
    {cells : List Cell} {next : P} {accs : List Access} {eff : List Effect}
    (look : u.strand? s.id = some st)
    (choice : env.overlap f.origin (u.counts f.origin).sites = true) :
    ∃ u' ids, applyControl env u s f fs (.overlap members cells next) accs eff = .next u' eff ∧
      u'.strand? s.id = some { s with mode := .joining ids cells next } := by
  let base := u.setCounts f.origin { u.counts f.origin with sites := (u.counts f.origin).sites + 1 }
  let out := startMembers base s.id f.origin (u.counts f.origin).sites cells s.reach 0 members
  refine ⟨(out.1.noteLaunch f.origin (u.counts f.origin).sites f.point).setStrand
    { s with mode := .joining out.2 cells next }, out.2, ?_, ?_⟩
  · simp only [applyControl, choice, ↓reduceIte] <;> rfl
  · refine FrameStep.strand?_setStrand_self _ (y := st) rfl ?_
    exact HeldLive.launch_keeps _ _ _ _ _ members base 0 look

/-- At a taken site the actual starter waits for its new members, and the
isolated run stays before its row. -/
theorem launched {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {ids : List StrandId} (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (pos : MemberPosition c env m y k st start n)
    (both : Both c m n y st t f fs a' b' evs (.overlap members cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = true)
    {u : Machine P} (step : stepBy c env m y = some u)
    (look : u.strand? y = some { st with steps := st.steps + 1, mode := .joining ids cells next }) :
    ∃ b ids', MemberWaiting c env u y k { st with steps := st.steps + 1, mode := .joining ids cells next } b
      ids' n ∧ ({ st with steps := st.steps + 1, mode := .joining ids cells next } : Strand P).completed = false ∧
      b.before = m ∧ b.starter = st ∧ b.start = u := by
  have id : st.id = y := pos.id
  have lookS : m.strand? st.id = some st := by rw [id]; exact both.lookS
  have step' : stepBy c env m st.id = some u := by rw [id]; exact step
  have look' : u.strand? st.id =
      some { st with steps := st.steps + 1, mode := .joining ids cells next } :=
    (congrArg (Machine.strand? u) id).trans look
  have room : m.exhausted env = false := by
    simp only [Machine.exhausted, List.any_eq_false]
    intro x _
    simp [facts.inexhaustible x.id x.steps]
  have run : Launch.Running c env m st f fs a' evs (.overlap members cells next) :=
    ⟨live, lookS, both.active, room, both.emptyS, both.control.2.2.2.2.2.1, both.framesS, both.rowS⟩
  let b : MemberSite P := ⟨m, st, f, members, cells, next, a', u⟩
  have waiting : MemberWaiting c env u y k
      { st with steps := st.steps + 1, mode := .joining ids cells next } b ids n := by
    refine ⟨⟨facts.reached, lookS, both.control.2.2.2.2.2.1, both.emptyS, ⟨fs, both.framesS⟩,
      ⟨evs, both.rowS⟩, choice, step', .refl _⟩, ⟨start, pos⟩, look, rfl, both.emptyS, look, ?_⟩
    intro z hz
    obtain ⟨fresh, child, key, found, unfinished, taken, mem⟩ :=
      Launch.takenChildren (Launch.reachedValid facts.reached) run choice step' look' rfl hz
    refine ⟨child, key, found, mem, ?_, ?_⟩
    · intro old
      obtain ⟨x, here⟩ := Birth.listed facts.reached z key old taken
      rw [fresh] at here
      cases here
    · intro done
      rw [unfinished] at done
      cases done
  exact ⟨b, ids, waiting, both.active, rfl, rfl, rfl⟩

/-! ## The step -/

/-- The step of a strand that owes nothing: its row, then its control. -/
theorem rowThen (live : m.ended = none) (look : m.strand? y = some st) (active : st.completed = false)
    (room : m.exhausted env = false) (empty : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok a' evs ctl) :
    stepStrand c env m y = applyControl env (m.afterStampedRow st.id a' evs (rowStamp c m a' st f fs ctl))
      (windowStrand { st with steps := st.steps + 1 } fs ctl (windowBoundary c m.store a' st f fs ctl))
      f fs ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  rw [stepStrand_row live look active room empty mode]
  simp only [rowStep, frames, Strand.reach] at row ⊢
  rw [Machine.afterStampedRow_eq, row] <;> rfl

theorem originAt {f : Frame P} {fs : List (Frame P)} (look : m.strand? y = some st)
    (frames : st.frames = f :: fs) : m.originOf y = f.origin := by
  simp only [Machine.originOf, look, Strand.origin, frames]

/-- The step a member that owes nothing takes, by the steps `MemberTakes`
tells. -/
theorem rowTransfer (facts : MemberFacts c env J V den T m) (empty : st.pending = [])
    (taken : k.taken = true) (member : (y, k) ∈ m.members) (running : m.ended = none)
    (pos : MemberPosition c env m y k st start n) (active : st.completed = false)
    (place : ∀ p, MemberNeeds c env n y p → PlaceAgrees m.store n.store p) :
    MemberStepResult c env m y (MemberTakes.MemberTransfer c env m y k st start n) := by
  have hist := memberLineage C P Q c env J V den T m facts y k st start member taken running
    pos.strand active pos.birth
  have agree := MemberParents.agreesNeeded facts hist pos place
  have solo := ReplaySides.soloFacts facts pos.birth running pos.alone
  obtain ⟨t, lookT, control, _⟩ := pos.control
  have emptyT := idle control empty
  have modeT : t.mode = .run := control.2.2.2.2.2.2.1
  have activeT : t.completed = false := control.2.1.symm.trans active
  obtain ⟨f, fs, framesT⟩ : ∃ f fs, t.frames = f :: fs := by
    cases framesT : t.frames with
    | cons f fs => exact ⟨f, fs, rfl⟩
    | nil =>
      have raw := stepStrand_row (c := c) solo.live lookT activeT (ReplayControl.soloRoom env n)
        emptyT modeT
      simp only [rowStep, framesT] at raw
      exact (solo.defined _ raw).elim
  have framesS : st.frames = f :: fs := control.1.trans framesT
  have reach : st.reach = t.reach := control.2.2.1
  -- The isolated step, and the actual row.
  obtain ⟨b', evs, ctl, after, run, stepN, needs⟩ :=
    Launch.soloStep solo.valid solo.live lookT activeT emptyT modeT framesT solo.defined solo.rows
  obtain ⟨v₂, e₂, ctlT, rfl⟩ := ReplaySteps.rowNextOf stepN lookT emptyT modeT framesT run.row
  obtain ⟨now, sources, _, notEnd⟩ := solo.rows _ _ _ _ _ _ lookT modeT emptyT framesT run.row
  obtain ⟨a', rowS, rowEdits⟩ := MemberRowRun.rowRuns _ run.row (fun x hx => agree _ (needs x hx))
  rw [← reach] at rowS
  have under : y <+: f.origin := by
    rw [← originAt pos.strand framesS]
    exact ObjectPlaces.originAlong (env' := env) facts.reached (.refl _) y
  have named : t.id.isEmpty = false := by
    rw [ReplaySteps.foundId lookT]
    cases h : y with
    | nil => exact (solo.nonroot h).elim
    | cons _ _ => rfl
  have both : Both c m n y st t f fs a' b' evs ctl :=
    ⟨pos.strand, lookT, control, active, empty, emptyT, framesS, framesT, rowS, run.row, under, now,
      notEnd, pos.counts, named⟩
  have room : m.exhausted env = false := by
    simp only [Machine.exhausted, List.any_eq_false]
    intro x _
    simp [facts.inexhaustible x.id x.steps]
  have raw := rowThen (c := c) (env := env) running pos.strand active room empty control.2.2.2.2.2.1
    framesS rowS
  by_cases site : ∃ members cells next, ctl = .overlap members cells next ∧
      env.overlap f.origin (m.counts f.origin).sites = true
  · obtain ⟨members, cells, next, rfl, choice⟩ := site
    obtain ⟨u, ids, move, look⟩ := takenMove (env := env) (f := f) (fs := fs)
      (u := rowMachine m st.id a' evs) (s := { st with steps := st.steps + 1 }) (members := members)
      (cells := cells) (next := next) (accs := RowEvent.accesses evs)
      (eff := ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
      ((ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands m st.id a' evs) _).trans
        (by rw [pos.id]; exact pos.strand))
      (by rw [ReplaySteps.rowMachine_counts]; exact choice)
    refine ⟨_, _, raw.trans move, fun turn => ?_⟩
    have stepM : stepBy c env m y = some (commit u
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)) := by
      simp only [stepBy, raw.trans move, turn, ↓reduceIte]
    have look' : (commit u (((RowEvent.accesses evs).filter Access.shared).map
        fun _ => Effect.shared)).strand? y =
        some { st with steps := st.steps + 1, mode := .joining ids cells next } :=
      (congrArg (Machine.strand? u) pos.id).symm.trans look
    obtain ⟨b, ids', waits⟩ := launched facts running pos both choice stepM look'
    exact ⟨_, .inr ⟨b, ids', waits⟩⟩
  -- The two sides of the control.
  let stampS := rowStamp c m a' st f fs ctl
  let stampT := rowStamp c n b' t f fs ctl
  have storeS := ReplaySteps.stamped_store m st.id a' evs stampS
  have storeT := ReplaySteps.stamped_store n t.id b' evs stampT
  have invM := FrameStep.inv_reaches facts.reached (FrameStep.inv_start c)
  have edits : Edited m.store n.store (m.afterStampedRow st.id a' evs stampS).store
      (n.afterStampedRow t.id b' evs stampT).store := by
    rw [storeS, storeT]
    exact rowEdits
  have rowEdits' : ∀ x ∈ RowEvent.accesses evs, PlaceAgrees (m.afterStampedRow st.id a' evs stampS).store
      (n.afterStampedRow t.id b' evs stampT).store x.place :=
    fun x hx => edits.place _ (agree _ (needs x hx)).1
  have sides : Sides m n (m.afterStampedRow st.id a' evs stampS) (n.afterStampedRow t.id b' evs stampT) y
      (windowStrand { st with steps := st.steps + 1 } fs ctl stampS.localBoundary)
      (windowStrand { t with steps := t.steps + 1 } fs ctl stampT.localBoundary) f := by
    refine
      { relU := by
          rw [Machine.afterStampedRow_eq]
          exact FrameStep.Rel.row (stamp := stampS) (FrameStep.Rel.refl invM) rowS
        relV := by
          rw [Machine.afterStampedRow_eq]
          exact FrameStep.Rel.row (stamp := stampT) (FrameStep.Rel.refl solo.frame) run.row
        originA := originAt pos.strand framesS
        originB := originAt lookT framesT
        foundA := ⟨_, pos.strand⟩
        foundB := ⟨_, lookT⟩
        counts := ?_
        id := control.2.2.2.2.2.2.2.1
        reach := reach
        memberS := control.2.2.2.2.2.2.2.2.1
        memberT := control.2.2.2.2.2.2.2.2.2.1
        toS := control.2.2.2.2.2.2.2.2.2.2.1
        toT := control.2.2.2.2.2.2.2.2.2.2.2
        named := named
        unique := ?_
        bind := ?_ }
    · rw [ReplaySteps.stamped_counts, ReplaySteps.stamped_counts]
      exact pos.counts _ under
    · rw [storeS]
      exact (Reachability.Clean.row _ (Reachability.reached facts.reached).1 rowS).1
    · intro name
      exact edits.place _ (place _ ⟨t, lookT, trivial, .inl ⟨f, fs, name, framesT, rfl⟩⟩)
  have shares : ∀ o dest next, ctl = .share o dest next →
      ∃ ob, (m.afterStampedRow st.id a' evs stampS).obj? o = some ob ∧ 0 < ob.handles := by
    rintro o dest next rfl
    have borrowed := ObjectPlaces.soloRoutes facts hist pos lookT framesT emptyT run.row
    obtain ⟨ob, found, _, counted⟩ := ObjectPlaces.coverReads (ObjectPlaces.stepLaw c) facts hist pos
      (fun p need _ => place p need) lookT borrowed.1 (fun p read _ => needs _ read)
      (fun _ h => h) (.inl borrowed.2)
    obtain ⟨ob', found', _, same⟩ := rowObject (s := st.id) (store := a') (evs := evs) (rowStamp c m a' st f fs (.share o dest next)) found
    exact ⟨ob', found', by rw [same]; exact counted⟩
  have shown : ∀ p,
      Shown (n.afterStampedRow t.id b' evs stampT) v₂ t.writes p →
      StorePut.Agrees (m.afterStampedRow st.id a' evs stampS).store (n.afterStampedRow t.id b' evs stampT).store p := by
    intro p h
    refine edits.entry p (agree p ?_)
    obtain ⟨admits, es, trace, ev, mem, kind⟩ :=
      Shown.within (rowLogs solo.frame.record) h (Logs.refl v₂)
    refine ⟨t, lookT, writeStorage admits, .inr ⟨_, stepN, .inl ⟨ev, ?_, _, kind, rfl⟩⟩⟩
    show ev ∈ v₂.trace.toList.drop n.trace.size
    rw [trace, show n.trace.size = n.trace.toList.length by simp, List.drop_left]
    exact mem
  obtain ⟨u₂, e, ctlS, edited⟩ := MemberRowControl.controlRuns sides (fun _ _ => rfl) now notEnd shares
    shown ctlT
  have here := MemberRowControl.asOrdered (env := env) (u := m.afterStampedRow st.id a' evs stampS)
    (s := (windowStrand { st with steps := st.steps + 1 } fs ctl stampS.localBoundary)) (f := f) (fs := fs) (ctl := ctl)
    (accs := RowEvent.accesses evs)
    (eff := ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
    (fun members cells next eq => by
      rw [ReplaySteps.stamped_counts]
      cases choice : env.overlap f.origin (m.counts f.origin).sites with
      | false => rfl
      | true => exact (site ⟨members, cells, next, eq, choice⟩).elim)
  refine ⟨u₂, e, raw.trans (here.trans ctlS), fun turn => ?_⟩
  have stepM : stepBy c env m y = some (commit u₂ e) := by
    simp only [stepBy, raw.trans (here.trans ctlS), turn, ↓reduceIte]
  obtain ⟨s', next⟩ := goesOn facts running pos solo.inv both ctlS ctlT stepM stepN
    (edits.trans edited)
  obtain ⟨left, right⟩ := MemberTakes.control_follows sides (fun _ _ => rfl) now notEnd shown ctlS ctlT edited
  have steps := MemberTakes.row_follows (e := e) (e₂ := e₂) invM.record solo.frame.record
    (fun x hx => edited.place _ (rowEdits' x hx)) left right
  refine ⟨s', .inl ⟨_, _, next, .refl _, .inr ⟨?_, stepN, steps⟩⟩⟩
  rintro ⟨s₀, x, xs, look, owes, _⟩
  obtain rfl := Option.some.inj (pos.strand.symm.trans look)
  rw [empty] at owes
  cases owes

theorem transferAt (facts : MemberFacts c env J V den T m) (empty : st.pending = []) :
    MemberTransferAt c env m y k st := by
  intro start n member taken running pos active place
  obtain ⟨n', e, raw, post⟩ := rowTransfer facts empty taken member running pos active place
  exact ⟨n', e, raw, fun turn => (post turn).advance⟩

end MemberRows

/-- A member's next row, a call, a return, a scheduling of releases or a
launch, is defined in the actual run where it is defined in isolation, and
leaves the comparison at the next position. -/
theorem memberRowTransfers : MemberRowTransfers := by
  intro C P Q _ c env J V den T m facts y k st empty
  exact MemberRows.transferAt facts empty

end Kernel
