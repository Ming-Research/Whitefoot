module

public import Whitefoot.ReferenceOrigins

/-! # The continuation of a writer's immediate receiver

The same activation faces the continuation on the ordered stack and
in a joining strand. No other activation can take its place while the
writer is outstanding.
-/

@[expose] public section


namespace Kernel

/-- What the references named may refer to where a nested group goes on is
listed where the enclosing group goes on, and lies outside the member that the
nested group stands in. -/
def RefFlow.resumesIn (w : RefFlow) (s outer : SourceSite) (parent : SoloMember) (r : String) : Bool :=
  (w.resume s).any fun q => (w.resume outer).any fun to =>
    (w.at_ q r).all fun x => decide (x ∈ w.at_ to r) && w.outsideRoot parent x

/-- A nested group goes on within the enclosing statement, or ends it. Then
the enclosing member hands back what the nested group left, so those
targets are checked against the enclosing group. -/
def SiteCode.nestedResume (code : SiteCode) : Bool :=
  code.sites.all fun s => s.form != .run || (code.base.source.fn? s.fn).any fun fn =>
    (s.positions.getLast?.bind fun last =>
      (followingWith fn.body last).map (stmtContinuation posInfo fn last)).all fun next =>
        code.sites.all fun outer => outer.fn != s.fn || (outer.form != .run || outer.solo.all fun parent =>
          parent.region == s.first || (!parent.region.isPrefixOf s.first ||
            ((parent.region.isPrefixOf next.1.1 && next.1.2 != memberReturnPhase) ||
              ((FnReads.of code.base.params code.base.source fn).outputs parent).all
                ((RefFlow.of (.of code.base.params code.base.source fn)).resumesIn s outer parent))))

end Kernel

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
    d.names = (FnReads.of c.code.base.params c.code.base.source fn).outputs member ∧
    d.site = s ∧ d.recipient = f.act := by
  obtain ⟨position, _, _, _, owed⟩ := Ledger.atLaunchEntry past run step live entry here found source
  rw [owed] at due
  split at due
  · cases due
  cases Option.some.inj due
  exact ⟨⟨Waiting.of_birth position run.frames run.empty rfl, facesAtLaunch past run step live⟩, rfl, rfl, rfl⟩

#print axioms Receiver.birth
#print axioms Receiver.own
#print axioms Receiver.beside

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {s : SourceSite} {fn : SourceFn}
  {a : ActId} {d : ReferenceDelivery} {q : SourcePt}

def Visible (pt : SourcePt) : Prop :=
  ∀ v, pt.caller = some (.member v) → pt.phase ≠ memberReturnPhase

/-- Inside a member the point after any row is inside it. -/
private theorem next_inside (v : MemberAt) (p : SourcePt) : (v.next p).inside = some v := by
  unfold MemberAt.next
  split
  · split <;> rfl
  · rfl

/-- After a nested group the point of its starter is visible, or what the
enclosing member hands back is checked at both continuations. -/
theorem resumeBack {pt : SourcePt} {code : SiteCode} {last : SPos} {target : Arrival}
    (point : pt.RunPoint code) (here : code.siteAt pt = some s)
    (found : code.base.source.fn? s.fn = some fn) (form : s.form = .run)
    (final : s.positions.getLast? = some last) (follows : followingWith fn.body last = some target)
    (checked : code.nestedResume = true) :
    let next := stmtContinuation posInfo fn last target
    let called := (posInfo fn last).any fun pi => callStatement code.base.params code.base.source pi.stmt
    let k := if next.1 == (last, 1) && !called then runLeavePhase else next.1.2
    ∀ v, pt.inside = some v → ∀ outer ∈ code.sites, outer.fn = s.fn → outer.form = .run →
      ∀ parent ∈ outer.solo, parent.region = v.region →
      Visible (backTo pt.inside {fn := s.fn, pos := next.1.1, phase := k}) ∨
        ∀ r ∈ (FnReads.of code.base.params code.base.source fn).outputs parent,
          (RefFlow.of (.of code.base.params code.base.source fn)).resumesIn s outer parent r = true := by
  intro next called k v inside outer mem name grouped parent part region
  obtain ⟨_, _, within, strict⟩ := point.enclosing here form v inside
  have check := List.all_eq_true.mp checked s (List.mem_of_find?_eq_some here)
  simp only [form, bne_self_eq_false, Bool.false_or, found, Option.any_some, final, Option.bind_some,
    follows, Option.map_some, Option.all_some] at check
  have group := List.all_eq_true.mp check outer mem
  simp only [name, grouped, bne_self_eq_false, Bool.false_or] at group
  have one := List.all_eq_true.mp group parent part
  simp only [region, beq_eq_false_iff_ne.mpr strict, List.isPrefixOf_iff_prefix.mpr within,
    Bool.not_true, Bool.false_or] at one
  rcases Bool.or_eq_true_iff.mp one with stay | hands
  · left
    obtain ⟨stay, phase⟩ := Bool.and_eq_true_iff.mp stay
    have phase := bne_iff_ne.mp phase
    have active : (if next.1 == (last, 1) && !called then runLeavePhase else next.1.2) ≠ memberReturnPhase := by
      split
      · decide
      · exact phase
    change v.region.isPrefixOf next.1.1 = true at stay
    rw [inside]
    simp only [backTo, MemberAt.next, stay, ↓reduceIte]
    exact fun _ _ => active
  · exact .inr fun r out => List.all_eq_true.mp hands r out

/-- After a group its starter stays inside the member it stood in. -/
theorem launched_inside {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {es : Launch.Entries SourcePt}
    {cells : List Cell} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store}
    {evs : List RowEvent} {q : SourcePt}
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (ready : s.ready fn f.point = true) : q.inside = f.point.inside := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs _ at row
  simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
  split at row
  · cases row
  · split at row
    · cases row
    · simp only [execRow] at row
      cases row
      cases f.point.inside with
      | none => rfl
      | some v => exact next_inside v _

/-- The destination is fixed at launch, before an enclosing member
can hide the continuation behind its own return phase. -/
def Destination (code : SiteCode) (s : SourceSite) (fn : SourceFn) (q : SourcePt) : Prop :=
  let w := RefFlow.of (.of code.base.params code.base.source fn)
  flowOf code.base.params code.base.source q = some w ∧
    ((∀ v, q.caller = some (.member v) → q.phase ≠ memberReturnPhase) →
      w.resume s = some (w.nodeAt q)) ∧
    (code.nestedResume = true → ∀ v, q.inside = some v → ∀ outer ∈ code.sites, outer.fn = s.fn →
      outer.form = .run → ∀ parent ∈ outer.solo, parent.region = v.region →
      Visible q ∨ ∀ r ∈ (FnReads.of code.base.params code.base.source fn).outputs parent,
        w.resumesIn s outer parent r = true)

/-- A target that a member may hand back: it lies outside the member, and is
listed where the launching group goes on. -/
def Settles (code : SiteCode) (d : ReferenceDelivery) (r : String) (x : BoundTarget) : Prop :=
  ∃ fn member node, code.base.source.fn? d.site.fn = some fn ∧ d.site.solo[d.member.index]? = some member ∧
    (RefFlow.of (.of code.base.params code.base.source fn)).resume d.site = some node ∧
    x ∈ (RefFlow.of (.of code.base.params code.base.source fn)).at_ node r ∧
    (RefFlow.of (.of code.base.params code.base.source fn)).outsideRoot member x = true

/-- A target where the nested group goes on may be handed back further. -/
theorem Settles.passed {code : SiteCode} {r : String} {node : FlowNode} {parent : SoloMember} {x : BoundTarget}
    (found : code.base.source.fn? d.site.fn = some fn) (index : d.site.solo[d.member.index]? = some parent)
    (ok : (RefFlow.of (.of code.base.params code.base.source fn)).resumesIn s d.site parent r = true)
    (resume : (RefFlow.of (.of code.base.params code.base.source fn)).resume s = some node)
    (mem : x ∈ (RefFlow.of (.of code.base.params code.base.source fn)).at_ node r) :
    Settles code d r x := by
  obtain ⟨q, atQ, rest⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨to, atTo, all⟩ := (Option.any_eq_true _ _).mp rest
  cases Option.some.inj (resume.symm.trans atQ)
  have one := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x mem)
  exact ⟨fn, parent, to, found, index, atTo, of_decide_eq_true one.1, one.2⟩

theorem destination {es : Launch.Entries SourcePt} {cells : List Cell}
    (point : f.point.RunPoint c.code)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (ready : s.ready fn f.point = true) :
    Destination c.code s fn q := by
  have inner := launched_inside run here found form ready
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
      refine ⟨?_, ?_, fun checked v inside =>
        resumeBack point here found form final follows checked v (inner.symm.trans inside)⟩
      · unfold flowOf
        rw [back.2.1, found]
        rfl
      · intro stays
        change w.resume s = some _
        rw [back.2.2.1 stays]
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
  rw [← Option.some.inj (result.1.symm.trans (dest.2.1 stays))]
  exact result.2

#print axioms destination
#print axioms Receiver.fits

end Kernel.ReferenceDelivery

namespace Kernel

namespace ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {s : SourceSite} {fn : SourceFn}
  {a : ActId} {d : ReferenceDelivery} {q : SourcePt} {src : StepSource}
  {ctl : Control SourcePt}

/-- A writer keeps the exact source member at the index of its launch
and the point at which its immediate receiver waits. Where that point is the
receiver's own return, what this writer may hand back may be handed on. -/
def Routed (code : SiteCode) (m : Machine SourcePt) (L : Ledger) (a : ActId) (pt : SourcePt) : Prop :=
  ∀ d, L.owed a = some d →
    ∃ v, pt.inside = some v ∧ d.site ∈ code.sites ∧ d.site.fn = v.fn ∧ d.site.form = .run ∧
      ∃ member, d.site.solo[d.member.index]? = some member ∧ member.region = v.region ∧
      ∃ fn, code.base.source.fn? d.site.fn = some fn ∧
        d.names = (FnReads.of code.base.params code.base.source fn).outputs member ∧
        (∀ x, (RefFlow.of (.of code.base.params code.base.source fn)).outsideRoot member x = true →
          v.targetsOutside x = true) ∧
        ∃ q, Receiver m a d q ∧ Destination code d.site fn q ∧
          ∀ e, L.owed d.recipient = some e → ¬ Visible q →
            ∀ r ∈ e.names, ∀ x, Settles code d r x → Settles code e r x

theorem Routed.move {pt : SourcePt} (prior : Routed c.code m L a pt) (past : Followed c env m L)
    (old : a ∈ m.store.acts) (same : q.inside = pt.inside)
    (keep : ∀ d p, Receiver m a d p → Receiver n a d p) :
    Routed c.code n (L.step c.code m src n) a q := by
  intro d due
  obtain ⟨v, inside, mem, name, form, member, index, region, fn, found, outputs, away, p, wait, dest, hands⟩ :=
    prior d (Ledger.owedBefore old due)
  obtain ⟨⟨_, held⟩, _⟩ := id wait
  exact ⟨v, same.trans inside, mem, name, form, member, index, region, fn, found, outputs, away,
    p, keep d p wait, dest, fun e debt => hands e (Ledger.owedBefore (held.alive past.reached).2 debt)⟩

/-- A frame that owes nothing waits for no recipient. -/
theorem Routed.quiet {pt : SourcePt} (free : L.owed a = none) : Routed c.code m L a pt :=
  fun d due => by rw [free] at due; cases due

theorem Routed.own (prior : Routed c.code m L f.act f.point)
    (past : Followed c env m L) (old : f.act ∈ m.store.acts)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (goes : Continues ctl) (same : q.inside = f.point.inside) :
    Routed c.code n (L.step c.code m (.strand t.id) n) f.act q :=
  prior.move (c := c) past old same fun _ _ h => h.own past run step live goes

theorem Routed.entry {es : Launch.Entries SourcePt} {cells : List Cell}
    (prior : Routed c.code m L f.act f.point) (old : f.act ∈ m.store.acts)
    (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells q))
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (ready : s.ready fn f.point = true)
    (made : s.positions.mapM
      (siteMember c.code.base.params c.code.base.source s fn f.point.inside f.act f.point.refs) = .ok es)
    (j : Nat) (e : SourcePt × Launch.Args) (entry : es[j]? = some e) :
    Routed c.code n (L.step c.code m (.strand t.id) n) (f.origin ++ [(m.counts f.origin).started + j], 0)
      e.1 := by
  obtain ⟨p, source, created⟩ :=
    (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e entry
  obtain ⟨pi, info, ⟨called, _, _⟩ | own⟩ := RowReasons.siteMember_entry created
  · have mem := List.mem_of_getElem? source
    simp only [SourceSite.solo, form, List.mem_map] at mem
    obtain ⟨x, pos, eq⟩ := mem
    have posP : p ∈ s.positions := by cases eq; exact pos
    exact .quiet (Ledger.owesNothing past run step live entry here found
      (by simpa only [form, beq_self_eq_true, ↓reduceIte] using source)
      (SiteCode.localEntries.quiet ok.localEntries (List.mem_of_find?_eq_some here) found posP info called))
  · intro d due
    have point := (ok.running past run).1
    have index := ((ok.checks.runOrigin ok.nested past run step live entry here found form source info
      point).2 d due).1
    have indexed : s.solo[if s.form == .run then j else 0]? = some (.statement s.first p) := by
      simpa only [form, beq_self_eq_true, ↓reduceIte] using source
    obtain ⟨wait, names, site, starter⟩ := Receiver.birth past run step live entry here found indexed due
    have mem := List.mem_of_find?_eq_some here
    have sep := (ok.checks.atSite mem found).1
    have agrees := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sep
      (SoloMember.statement s.first p, j) (List.mk_mem_zipIdx_iff_getElem?.mpr source))).1
    have away : ∀ x, (RefFlow.of (.of c.code.base.params c.code.base.source fn)).outsideRoot
        (.statement s.first p) x = true →
        (runMember s.fn fn f.point.inside f.act p pi (f.point.refs.map (·.1))).targetsOutside x = true := by
      intro x allowed
      have result := RefFlow.outsideRoot.targets allowed (by rw [RefFlow.of_reads]; exact agrees)
        (by rw [RefFlow.of_reads]; exact info) s.fn f.point.inside f.act (f.point.refs.map (·.1))
      rw [RefFlow.of_reads] at result
      exact result
    refine ⟨runMember s.fn fn f.point.inside f.act p pi (f.point.refs.map (·.1)), ?_,
      by rw [site]; exact mem, congrArg SourceSite.fn site, by rw [site]; exact form, .statement s.first p,
      by rw [site, index]; exact source, rfl, fn, by rw [site]; exact found, names, away, q, wait,
      by rw [site]; exact destination point run here found form ready, ?_⟩
    · rw [own]
      exact next_inside _ _
    · intro outer debt hidden r out x settles
      rw [starter] at debt
      obtain ⟨v, inside, mem', name', form', parent, atParent, region, g, found', names', _⟩ :=
        prior outer (Ledger.owedBefore old debt)
      have dest := destination point run here found form ready
      obtain ⟨_, same, _⟩ := point.enclosing here form v inside
      have fnEq : outer.site.fn = s.fn := name'.trans same
      rw [fnEq, found] at found'
      cases Option.some.inj found'
      have to := (launched_inside run here found form ready).trans inside
      have checked := (dest.2.2 resumes v to outer.site mem' fnEq form' parent
        (List.mem_of_getElem? atParent) region).resolve_left hidden r (names' ▸ out)
      obtain ⟨_, _, node, lookup, _, resume, target, _⟩ := settles
      rw [site] at lookup resume
      rw [found] at lookup
      cases Option.some.inj lookup
      exact .passed (by rw [fnEq]; exact found) atParent checked resume target

theorem Routed.site (prior : Routed c.code m L f.act f.point)
    (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (past : Followed c env m L) (old : f.act ∈ m.store.acts)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) :
    StandingFrames.LeadsAt (Routed c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have back : ∀ q : SourcePt, q.caller = none → (backTo f.point.inside q).inside = f.point.inside := by
    intro q plain
    cases f.point.inside with
    | none => simp [backTo, SourcePt.inside, plain]
    | some v => exact next_inside v q
  refine SiteCode.siteMoves run here ?_ ?_ ?_
  · intro refs _ eq
    subst eq
    exact prior.own past old run step live trivial rfl
  · intro fn es cells q found form ready made eq plain
    subst eq
    exact ⟨prior.own past old run step live trivial (back q plain), fun j e entry =>
      prior.entry old ok resumes past run step live here found form ready made j e entry⟩
  · intro fn es cells pi a found form info eq
    subst eq
    have solo := SourceSite.solo_loop form
    have origin := ok.checks.loopOrigin (List.mem_of_find?_eq_some here) found solo info f.point.inside f.act
      (f.point.refs.map (·.1))
    have other : (s.form == .run) = false := beq_eq_false_iff_ne.mpr form
    exact ⟨prior.own past old run step live trivial (back _ rfl), fun j e entry _ =>
      .quiet (Ledger.owesNothing past run step live entry here found
        (by simp only [solo, other, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero]) origin.1)⟩

theorem Routed.away (prior : Routed c.code m L f.act f.point)
    (ok : ReferenceRun c.code) (past : Followed c env m L) (old : f.act ∈ m.store.acts)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (Routed c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  refine ok.source.moves past run step live noSite ?_ ?_ ?_
  · intro outer q _ d due
    have previous := Ledger.owedBefore old due
    rw [RunFrame.free (f := f) (ok.running past run) outer] at previous
    cases previous
  · intro v fn raw role _ source q _ _
    exact prior.own past old run step live source.goes
      ((next_inside v q).trans (by simp [SourcePt.inside, role]))
  · intro q a _ new_ _
    exact .quiet (Ledger.freshOwes run live noSite new_)

theorem Routed.reached (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On (Routed c.code m L) m := by
  induction past with
  | start => exact fun _ _ _ _ _ due => by cases due
  | @step u z R source before step ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases source <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    refine (StandingFrames.stepAtFrame (K' := Routed c.code z (R.step c.code u source z))
      before.reached step (ih active) ?_ ?_ ?_).resolve_left (fun bad => bad live)
    · intro empty b p prior
      have same : R.step c.code u source z =
          { R with opened := R.entered (flowOf c.code.base.params c.code.base.source) u source z } := by
        unfold Ledger.step Ledger.stepIn
        rw [ite_eq_left live, empty]
      rw [same]
      intro debt due
      obtain ⟨v, inside, mem, name, form, member, index, region, fn, found, outputs, away, pos,
        wait, rest⟩ :=
        prior debt due
      exact ⟨v, inside, mem, name, form, member, index, region, fn, found, outputs, away, pos,
        wait.beside before step live (by simp [empty]), rest⟩
    · intro g frame b p old other prior
      apply prior.move (c := c) before old rfl
      intro debt pos wait
      apply wait.beside before step live
      intro x eq
      cases Option.some.inj (frame.symm.trans eq)
      exact other.symm
    · intro g frame old prior id which st lookup out events control row
      subst source
      obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
        (n := z) step frame lookup row
      subst id
      cases here : c.code.siteAt g.point with
      | none => exact prior.away ok before old run step live here
      | some s => exact prior.site ok resumes before old run step live here

#print axioms Routed.reached

end ReferenceDelivery
end Kernel

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {v : MemberAt} {q : SourcePt}
  {ctl : Control SourcePt}

/-- Once the original edge has been hidden, each name has its result, or
waits for a member of the group that ended the block. -/
def Outcome (code : SiteCode) (m : Machine SourcePt) (L : Ledger) (a : ActId) (d : ReferenceDelivery)
    (r : String) : Prop :=
  (∃ e, L.refs a r = some e ∧ Settles code d r e.target) ∨
    ∃ b e u, Waiting m b e u ∧ L.owed b = some e ∧ e.recipient = a ∧ r ∈ e.names

theorem Routed.exit (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase)
    (edge : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
      (∃ t, stmtAt w.reads.f.body f.point.pos = some t) ∧
        w.nodeAt q ∈ w.reads.flowEdges (w.nodeAt f.point))
    (leaves : v.region.isPrefixOf q.pos = false) :
    ∀ d, (L.step c.code m (.strand t.id) n).owed f.act = some d → ∀ r ∈ d.names,
      Outcome c.code n (L.step c.code m (.strand t.id) n) f.act d r := by
  intro d due r out
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have route := Routed.reached ok resumes past run.live t (List.mem_of_find?_eq_some run.lookup) f facing
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  have prior := Ledger.owedBefore alive due
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  obtain ⟨x, actual, mem, same, _, member, index, region, fn, found, names, _⟩ := route d prior
  cases Option.some.inj (inside.symm.trans actual)
  have before := ok.running past run
  obtain ⟨_, name, within, _⟩ := before.1 v inside
  obtain ⟨y, here, owner⟩ := before.2 d prior
  cases Option.some.inj (inside.symm.trans here)
  let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
  have flow : flowOf c.code.base.params c.code.base.source f.point = some w := by
    unfold flowOf
    rw [← name, ← same, found]
    rfl
  have checks := List.all_eq_true.mp ok.checks.transfers d.site mem
  rw [found, Option.any_some] at checks
  have closed : w.closed = true := (Bool.and_eq_true_iff.mp checks).1
  have trans : w.transfers d.site = true := (Bool.and_eq_true_iff.mp checks).2
  have start : member.region.isPrefixOf (w.nodeAt f.point).1 = true := by
    rw [region]
    exact List.isPrefixOf_iff_prefix.mpr within
  have stop : member.region.isPrefixOf (w.nodeAt q).1 = false := by
    rw [region]
    exact leaves
  have writes : r ∈ w.reads.outputs member := by
    unfold w
    rw [RefFlow.of_reads, ← names]
    exact out
  obtain ⟨_, node, resume, record, target, allowed⟩ := listed.exitRecord past run step live away role
    ordinary flow closed trans (List.mem_of_getElem? index) writes (owner.2.1.symm ▸ out)
    start (edge w flow).1 (edge w flow).2 stop
  exact .inl ⟨_, record, fn, member, node, found, index, resume, target, allowed⟩

#print axioms Routed.exit

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {src : StepSource} {y : Strand SourcePt} {g : Frame SourcePt} {v : MemberAt}

/-- The row of a site leaves its starter on its strand. -/
theorem siteContinues {c : Started SiteCode} {s : SourceSite} {t : Strand SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (run : Launch.Running c env m t f fs store evs ctl) (here : c.code.siteAt f.point = some s) :
    Continues ctl := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, here] at row
  refine own_execRow_finishes t.reach ?_ row
  unfold siteRow
  split
  · exact .outside _
  · split
    · split
      · split
        · exact .outside _
        · split
          · exact .outside _
          · exact .finish _ trivial
      · exact readRefs_finishes _ (fun _ => .finish _ trivial) _ _
    · split
      · exact .finish _ trivial
      · exact .outside _

variable {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {d : ReferenceDelivery} {r : String}

/-- A writer that still owes its references after its row stays on its strand. -/
theorem continues (ok : ReferenceRun c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (debt : L.owed f.act = some d)
    (still : (L.step c.code m (.strand t.id) n).owed f.act = some d) : Continues ctl := by
  cases here : c.code.siteAt f.point with
  | some s => exact siteContinues run here
  | none =>
    obtain ⟨v, inside, _⟩ := (ok.running past run).2 d debt
    rcases (ok.source.goodAt past run).roles here with role | ⟨_, role, _⟩ | ⟨w, role, _⟩
    · simp [SourcePt.inside, role] at inside
    · simp [SourcePt.inside, role] at inside
    · by_cases last : f.point.phase = memberReturnPhase
      · have cleared := (ok.returned past run step live here role last debt).2.1.cleared
        rw [still] at cleared
        cases cleared
      · obtain ⟨_, _, row⟩ := ok.source.memberRow past run step live here role last
        exact row.goes

def AtExit (code : SiteCode) (m : Machine SourcePt) (L : Ledger) (a : ActId) (p : SourcePt) : Prop :=
  ∀ v, p.caller = some (.member v) → p.phase = memberReturnPhase →
    ∀ d, L.owed a = some d → ∀ r ∈ d.names, Outcome code m L a d r

/-- When a member's return row runs, no nested group is outstanding. The
record of each name is the one to hand back, and its target lies outside. -/
theorem AtExit.sends (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs ctl)
    (exit : AtExit c.code m L f.act f.point) (role : f.point.caller = some (.member v))
    (last : f.point.phase = memberReturnPhase) (due : L.owed f.act = some d) (out : r ∈ d.names) :
    ∃ e, L.refs f.act r = some e ∧ Settles c.code d r e.target ∧ L.sends v f.act r = true := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  rcases exit v role last d due r out with ⟨e, saved, settles⟩ | ⟨_, _, _, wait, _, to, _⟩
  · refine ⟨e, saved, settles, ?_⟩
    have facing : f ∈ t.facing := by
      unfold Strand.facing
      rw [run.mode, run.frames]
      exact List.mem_cons_self
    have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
    obtain ⟨x, atX, _, _, _, member, index, _, fn, found, _, outside, _⟩ :=
      Routed.reached ok resumes past run.live t (List.mem_of_find?_eq_some run.lookup) f facing d due
    cases Option.some.inj (inside.symm.trans atX)
    obtain ⟨y, atY, owner⟩ := (ok.running past run).2 d due
    cases Option.some.inj (inside.symm.trans atY)
    obtain ⟨fn', member', _, found', index', _, _, allowed⟩ := settles
    rw [found] at found'
    cases Option.some.inj found'
    rw [index] at index'
    cases Option.some.inj index'
    unfold Ledger.sends
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (owner.2.1.symm ▸ out), (owner.2.2 r out).2⟩, ?_⟩
    rw [saved, Option.any_some]
    exact outside _ allowed
  · exact (wait.not_running past.reached frame to.symm).elim

/-- A nested delivery that reaches a member at its return leaves a result
that the member may hand back. Any other step leaves the results there and
the outstanding members as they are. -/
theorem AtExit.beside (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (past : Followed c env m L) (step : stepAt c env m src = some n) (live : n.ended = none)
    (exits : StandingFrames.On (AtExit c.code m L) m) (hy : y ∈ m.strands) (hg : g ∈ y.facing)
    (old : g.act ∈ m.store.acts) (other : ∀ f, rowFrame? m src = some f → g.act ≠ f.act) :
    AtExit c.code n (L.step c.code m src n) g.act g.point := by
  intro w tag last d due r out
  have before := Ledger.owedBefore old due
  have prior := exits y hy g hg w tag last d before r out
  by_cases writes : Writes c.code m L src g.act r
  · obtain ⟨f, x, e, frame, away, role, _, final, debt, owner, sent⟩ := writes
    obtain ⟨t, fs, store, evs, ctl, rfl, run, move⟩ := Followed.runningAt frame step
    have facing : f ∈ t.facing := by
      unfold Strand.facing
      rw [run.mode, run.frames]
      exact List.mem_cons_self
    have present := List.mem_of_find?_eq_some run.lookup
    have inside : f.point.inside = some x := by simp [SourcePt.inside, role]
    obtain ⟨z, atZ, direct⟩ := (ok.running past run).2 e debt
    cases Option.some.inj (inside.symm.trans atZ)
    have bound := List.contains_iff_mem.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sent).1).1
    rw [direct.2.1] at bound
    have to : g.act = e.recipient := owner.trans (direct.2.2 r bound).1
    obtain ⟨record, saved, settles, _⟩ :=
      AtExit.sends ok resumes past run (exits t present f facing) role final debt bound
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, q, wait, _, hands⟩ :=
      Routed.reached ok resumes past run.live t present f facing e debt
    have eq : g.point = q := wait.2 y hy g hg to
    have hidden : ¬ Visible q := fun visible => visible w (eq ▸ tag) (eq ▸ last)
    have result := hands d (to ▸ before) hidden r out _ settles
    refine .inl ⟨record, ?_, result⟩
    rw [(ok.returned past run move live away role final debt).2.1.record g.act old r, ite_eq_left ⟨to, sent⟩]
    exact saved
  · have kept := keepsBeside (c := c) (n := n) old other writes
    rcases prior with ⟨record, saved, settles⟩ | ⟨b, e, u, wait, debt, to, name⟩
    · exact .inl ⟨record, kept.trans saved, settles⟩
    · by_cases still : (L.step c.code m src n).owed b = some e
      · refine .inr ⟨b, e, u, ?_, still, to, name⟩
        by_cases own : ∃ f, rowFrame? m src = some f ∧ f.act = b
        · obtain ⟨f, frame, rfl⟩ := own
          obtain ⟨t, fs, store, evs, ctl, rfl, run, move⟩ := Followed.runningAt frame step
          have key := wait.writerId past.reached run.lookup run.frames rfl
          obtain ⟨post, lookup, remains⟩ := staysOnStack run move (continues ok past run move live debt still)
          rw [key] at lookup
          exact wait.step (src := .strand t.id) past.reached step lookup remains
        · exact wait.beside past.reached step live fun f frame eq => own ⟨f, frame, eq⟩
      · obtain ⟨f, x, frame, rfl, away, role, valid, final⟩ :=
          Ledger.owed_until_return (c := c) debt (wait.alive past.reached).1 still
        refine (writes ?_).elim
        obtain ⟨t, fs, store, evs, ctl, rfl, run, move⟩ := Followed.runningAt frame step
        have facing : f ∈ t.facing := by
          unfold Strand.facing
          rw [run.mode, run.frames]
          exact List.mem_cons_self
        have inside : f.point.inside = some x := by simp [SourcePt.inside, role]
        obtain ⟨z, atZ, direct⟩ := (ok.running past run).2 e debt
        cases Option.some.inj (inside.symm.trans atZ)
        obtain ⟨_, _, _, sent⟩ := AtExit.sends ok resumes past run
          (exits t (List.mem_of_find?_eq_some run.lookup) f facing) role final debt name
        exact ⟨f, x, e, frame, away, role, valid, final, debt, to.symm.trans (direct.2.2 r name).1.symm, sent⟩

#print axioms AtExit.sends
#print axioms AtExit.beside

end Kernel.ReferenceDelivery
