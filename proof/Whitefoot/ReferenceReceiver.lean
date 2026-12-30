import Whitefoot.ReferenceControls

/-! # The continuation of a writer's immediate receiver

The same activation faces the continuation on the ordered stack and
in a joining strand. No other activation can take its place while the
writer is outstanding.
-/

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
  {a : ActId} {d : ReferenceDelivery} {u : StrandId} {q : SourcePt} {src : StepSource}

def Faces (a : ActId) (q : SourcePt) (b : ActId) (p : SourcePt) : Prop :=
  b = a → p = q

theorem facesAtLaunch {es : Launch.Entries SourcePt} {cells : List Cell}
    (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) :
    StandingFrames.On (Faces f.act q) n := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  refine (StandingFrames.stepAtFrame (src := .strand t.id)
    (K := fun _ _ => True) (K' := Faces f.act q) past.reached step
    (fun _ _ _ _ => trivial) (by simp [frame]) ?_ ?_).resolve_left (fun bad => bad live)
  · intro g atRow b p _ other _ same
    cases Option.some.inj (frame.symm.trans atRow)
    exact (other same).elim
  · intro g atRow old _ id which st lookup out events control row
    cases Option.some.inj (frame.symm.trans atRow)
    have key : t.id = id := by injection which
    subst id
    cases Option.some.inj (run.lookup.symm.trans lookup)
    have eq := run.row.symm.trans row
    cases eq
    constructor
    · exact fun _ => rfl
    · intro j e entry b fresh _ same
      exact (fresh (same.symm ▸ old)).elim

private theorem away {b : ActId} {old : List ActId} {count : Counts}
    {added : List (StrandId × MemberKey)} (active : b ∈ old) (other : f.act ≠ b) :
    StandingFrames.LeadsAt (Faces b q) f count old added ctl := by
  have now : ∀ p, Faces b q f.act p := fun _ eq => (other eq).elim
  have fresh : ∀ p a, a ∉ old → Faces b q a p :=
    fun _ _ new_ eq => (new_ (eq.symm ▸ active)).elim
  apply StandingFrames.leadsAt_of_leadsTo
  cases ctl <;> simp only [Control.LeadsTo] <;> first
    | exact now _
    | exact ⟨now _, fun a h _ => fresh _ a h⟩
    | exact fun a h _ => fresh _ a h
    | exact ⟨now _, fun _ _ a h _ => fresh _ a h⟩
    | trivial

theorem Waiting.faces (wait : Waiting m a d u) (past : Followed c env m L)
    (step : stepAt c env m src = some n) (live : n.ended = none)
    (before : StandingFrames.On (Faces d.recipient q) m) :
    StandingFrames.On (Faces d.recipient q) n := by
  refine (StandingFrames.stepAtFrame (K' := Faces d.recipient q) past.reached step before
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left (fun bad => bad live)
  intro g frame _ _ id which st lookup out events control row
  exact away (wait.alive past.reached).2 (wait.not_running past.reached frame)

/-- Keep the point supplied by this launch, including when the next
step is a launch by the writer itself. -/
def Receiver (m : Machine SourcePt) (a : ActId) (d : ReferenceDelivery) (q : SourcePt) : Prop :=
  (∃ u, Waiting m a d u) ∧ StandingFrames.On (Faces d.recipient q) m

theorem Receiver.beside (before : Receiver m a d q) (past : Followed c env m L)
    (step : stepAt c env m src = some n) (live : n.ended = none)
    (other : ∀ g, rowFrame? m src = some g → g.act ≠ a) :
    Receiver n a d q := by
  obtain ⟨⟨u, wait⟩, faces⟩ := before
  exact ⟨⟨u, wait.beside past.reached step live other⟩, wait.faces past step live faces⟩

theorem Receiver.own (before : Receiver m f.act d q) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (goes : Continues ctl) : Receiver n f.act d q := by
  obtain ⟨⟨u, wait⟩, faces⟩ := before
  have key := wait.writerId past.reached run.lookup run.frames rfl
  obtain ⟨post, lookup, remains⟩ := staysOnStack run step goes
  rw [key] at lookup
  exact ⟨⟨u, wait.step (src := .strand t.id) past.reached step lookup remains⟩,
    wait.faces (src := .strand t.id) past step live faces⟩

theorem Receiver.birth {es : Launch.Entries SourcePt} {cells : List Cell}
    {j : Nat} {e : SourcePt × Launch.Args} {s : SourceSite} {fn : SourceFn} {member : SoloMember}
    (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (source : s.solo[if s.form == .run then j else 0]? = some member)
    (due : (L.step c.code m (.strand t.id) n).owed
      (f.origin ++ [(m.counts f.origin).started + j], 0) = some d) :
    Receiver n (f.origin ++ [(m.counts f.origin).started + j], 0) d q ∧
    d.names = (FnReads.of c.code.base.params c.code.base.source fn).outputs member := by
  obtain ⟨position, _, _, _, owed⟩ := Ledger.atLaunchEntry past run step live entry here found source
  rw [owed] at due
  split at due
  · cases due
  cases Option.some.inj due
  exact ⟨⟨Waiting.of_birth position run.frames run.empty rfl, facesAtLaunch past run step live⟩, rfl⟩

#print axioms Receiver.birth
#print axioms Receiver.own
#print axioms Receiver.beside

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {s : SourceSite} {fn : SourceFn}
  {a : ActId} {d : ReferenceDelivery} {q : SourcePt}

/-- The destination is fixed at launch, before an enclosing member
can hide the continuation behind its own return phase. -/
def Destination (code : SiteCode) (s : SourceSite) (fn : SourceFn) (q : SourcePt) : Prop :=
  let w := RefFlow.of (.of code.base.params code.base.source fn)
  flowOf code.base.params code.base.source q = some w ∧
    ((∀ v, q.caller = some (.member v) → q.phase ≠ memberReturnPhase) →
      w.resume s = some (w.nodeAt q))

theorem destination {es : Launch.Entries SourcePt} {cells : List Cell}
    (point : f.point.RunPoint c.code)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (ready : s.ready fn f.point = true) :
    Destination c.code s fn q := by
  let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
  have same : ∀ v, f.point.inside = some v → v.fn = s.fn :=
    fun v h => (point.enclosing here form v h).2.1
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs _ at row
  simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
  split at row
  · cases row
  · rename_i members made
    split at row
    · cases row
    · rename_i last target endsAt
      obtain ⟨p, final, goes⟩ := Option.bind_eq_some_iff.mp endsAt
      obtain ⟨a, follows, eq⟩ := Option.map_eq_some_iff.mp goes
      cases eq
      simp only [execRow] at row
      cases row
      have back := ReferenceChecks.backNode same (stmtContinuation posInfo fn last target).1.1
        (if (stmtContinuation posInfo fn last target).1 == (last, 1) &&
          !(posInfo fn last).any (fun pi => callStatement c.code.base.params c.code.base.source pi.stmt)
        then runLeavePhase else (stmtContinuation posInfo fn last target).1.2) w
      constructor
      · unfold flowOf
        rw [back.2.1, found]
        rfl
      · intro stays
        change w.resume s = some _
        rw [back.2.2 stays]
        simp [w, RefFlow.resume, RefFlow.of_reads, FnReads.of, form, final, follows]

theorem Receiver.fits {code : SiteCode} {r : String} {node : FlowNode}
    (receiver : Receiver m a d q) (dest : Destination code s fn q)
    (result : let w := RefFlow.of (.of code.base.params code.base.source fn)
              w.resume s = some node ∧ (L.now w.reads a r).target ∈ w.at_ node r) :
    ∀ y ∈ m.strands, ∀ g ∈ y.facing, g.act = d.recipient →
      RefersAsListed.Fits L a code g.point r := by
  intro y hy g hg same
  rw [receiver.2 y hy g hg same]
  intro _ stays w flow _
  cases Option.some.inj (flow.symm.trans dest.1)
  rw [← Option.some.inj (result.1.symm.trans (dest.2 stays))]
  exact result.2

#print axioms destination
#print axioms Receiver.fits

end Kernel.ReferenceDelivery
