module

public import Whitefoot.ReferenceControls

/-! # The continuation of a writer's immediate receiver

The same activation faces the continuation on the ordered stack and
in a joining strand. No other activation can take its place while the
writer is outstanding.
-/

@[expose] public section


namespace Kernel

/-- A nested group completes within the enclosing statement. In
particular the leave row, when present, precedes the enclosing return. -/
def SiteCode.visibleResume (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    (s.positions.getLast?.bind fun last =>
      (followingWith fn.body last).map (stmtContinuation posInfo fn last)).all fun next =>
        code.sites.all fun outer => outer.fn != s.fn || outer.solo.all fun parent =>
          parent.region == s.first || !parent.region.isPrefixOf s.first ||
            parent.region.isPrefixOf next.1.1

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

def Visible (pt : SourcePt) : Prop :=
  ∀ v, pt.caller = some (.member v) → pt.phase ≠ memberReturnPhase

theorem visibleBack {pt : SourcePt} {code : SiteCode} {last : SPos} {target : Arrival}
    (point : pt.RunPoint code) (here : code.siteAt pt = some s)
    (found : code.base.source.fn? s.fn = some fn) (form : s.form = .run)
    (final : s.positions.getLast? = some last) (follows : followingWith fn.body last = some target)
    (tested : ReferenceControls.checked code = true) (visible : code.visibleResume = true) :
    let next := stmtContinuation posInfo fn last target
    let called := (posInfo fn last).any fun pi => callStatement code.base.params code.base.source pi.stmt
    let k := if next.1 == (last, 1) && !called then runLeavePhase else next.1.2
    Visible (backTo pt.inside {fn := s.fn, pos := next.1.1, phase := k}) := by
  intro next called k
  cases inside : pt.inside with
  | none =>
    intro _ role
    cases role
  | some v =>
    obtain ⟨⟨outer, mem, name, parent, part, region, _⟩, same, within, strict⟩ :=
      point.enclosing here form v inside
    have check := List.all_eq_true.mp visible s (List.mem_of_find?_eq_some here)
    simp only [found, Option.any_some, final, Option.bind_some, follows, Option.map_some,
      Option.all_some] at check
    have group := List.all_eq_true.mp check outer mem
    simp only [name, same, bne_self_eq_false, Bool.false_or] at group
    have stay := List.all_eq_true.mp group parent part
    simp only [region, beq_eq_false_iff_ne.mpr strict, List.isPrefixOf_iff_prefix.mpr within,
      Bool.not_true, Bool.false_or] at stay
    have allowed := List.all_eq_true.mp tested s (List.mem_of_find?_eq_some here)
    rw [found, Option.any_some] at allowed
    have resume := (Bool.and_eq_true_iff.mp allowed).1
    simp only [ReferenceControls.resume, final, Option.bind_some, follows, Option.map_some,
      Option.all_some] at resume
    have active : k ≠ memberReturnPhase := by
      intro lastPhase
      change (ReferenceControls.phase k || (k == runLeavePhase && code.inRun s.fn next.1.1)) = true at resume
      rw [lastPhase] at resume
      cases resume
    change v.region.isPrefixOf next.1.1 = true at stay
    simp only [backTo, MemberAt.next, stay, ↓reduceIte]
    exact fun _ _ => active

/-- The destination is fixed at launch, before an enclosing member
can hide the continuation behind its own return phase. -/
def Destination (code : SiteCode) (s : SourceSite) (fn : SourceFn) (q : SourcePt) : Prop :=
  let w := RefFlow.of (.of code.base.params code.base.source fn)
  flowOf code.base.params code.base.source q = some w ∧
    ((∀ v, q.caller = some (.member v) → q.phase ≠ memberReturnPhase) →
      w.resume s = some (w.nodeAt q)) ∧
    (ReferenceControls.checked code = true → code.visibleResume = true → Visible q)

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
      refine ⟨?_, ?_, visibleBack point here found form final follows⟩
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
and the point at which its immediate receiver waits. -/
def Routed (code : SiteCode) (m : Machine SourcePt) (L : Ledger) (a : ActId) (pt : SourcePt) : Prop :=
  ∀ d, L.owed a = some d →
    ∃ v, pt.inside = some v ∧ ∃ s ∈ code.sites, s.fn = v.fn ∧
      ∃ member, s.solo[d.member.index]? = some member ∧ member.region = v.region ∧
      ∃ fn, code.base.source.fn? s.fn = some fn ∧
        d.names = (FnReads.of code.base.params code.base.source fn).outputs member ∧
        (∀ x, (RefFlow.of (.of code.base.params code.base.source fn)).outsideRoot member x = true →
          v.targetsOutside x = true) ∧
        ∃ q, Receiver m a d q ∧ Destination code s fn q

theorem Routed.move {pt : SourcePt} (prior : Routed c.code m L a pt)
    (old : a ∈ m.store.acts) (same : q.inside = pt.inside)
    (keep : ∀ d p, Receiver m a d p → Receiver n a d p) :
    Routed c.code n (L.step c.code m src n) a q := by
  intro d due
  obtain ⟨v, inside, site, mem, name, member, index, region, fn, found, outputs, away, p, wait, dest⟩ :=
    prior d (Ledger.owedBefore old due)
  exact ⟨v, same.trans inside, site, mem, name, member, index, region, fn, found, outputs, away,
    p, keep d p wait, dest⟩

theorem Routed.own (prior : Routed c.code m L f.act f.point)
    (past : Followed c env m L) (old : f.act ∈ m.store.acts)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (goes : Continues ctl) (same : q.inside = f.point.inside) :
    Routed c.code n (L.step c.code m (.strand t.id) n) f.act q :=
  prior.move (c := c) old same fun _ _ h => h.own past run step live goes

theorem Routed.entry {es : Launch.Entries SourcePt} {cells : List Cell}
    (ok : ReferenceRun c.code) (past : Followed c env m L)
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
  · have all := List.all_eq_true.mp ok.localEntries s (List.mem_of_find?_eq_some here)
    rw [found, Option.any_some] at all
    have mem := List.mem_of_getElem? source
    simp only [SourceSite.solo, form, List.mem_map] at mem
    obtain ⟨x, pos, eq⟩ := mem
    have posP : p ∈ s.positions := by cases eq; exact pos
    have allowed := List.all_eq_true.mp all p posP
    simp [info, called] at allowed
  · intro d due
    have point := (ok.running past run).1
    have index := ((ok.checks.runOrigin ok.nested past run step live entry here found form source info
      point).2 d due).1
    have indexed : s.solo[if s.form == .run then j else 0]? = some (.statement s.first p) := by
      simpa only [form, beq_self_eq_true, ↓reduceIte] using source
    obtain ⟨wait, names⟩ := Receiver.birth past run step live entry here found indexed due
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
      s, mem, rfl, .statement s.first p, by rw [index]; exact source,
      rfl, fn, found, names, away, q, wait, destination point run here found form ready⟩
    rw [own]
    unfold MemberAt.next
    split <;> rfl

theorem Routed.site (prior : Routed c.code m L f.act f.point)
    (ok : ReferenceRun c.code) (past : Followed c env m L) (old : f.act ∈ m.store.acts)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (form : s.form = .run) :
    StandingFrames.LeadsAt (Routed c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  cases found : c.code.base.source.fn? s.fn with
  | none =>
    simp only [SiteCode.rowAt, here, siteRow, found, execRow] at row
    cases row
  | some fn =>
    cases ready : s.ready fn f.point with
    | false =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      have prep : ∃ refs, ctl = .goto { f.point with caller := some (.launch none refs f.point.inside) } :=
        own_execRow_finishes (Q := fun k => ∃ refs,
          k = .goto { f.point with caller := some (.launch none refs f.point.inside) }) t.reach
          (readRefs_finishes (homeIn f.point.inside f.act)
            (k := fun refs => .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
            (fun refs => .finish _ ⟨refs, rfl⟩) (usedRefs fn s.positions) []) row
      obtain ⟨refs, rfl⟩ := prep
      exact prior.own past old run step live (.inl ⟨_, rfl⟩) rfl
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · rename_i members made
        split at row
        · cases row
        · simp only [execRow] at row
          cases row
          constructor
          · apply prior.own past old run step live (.inr (.inl ⟨_, _, _, rfl⟩))
            cases inside : f.point.inside with
            | none => rfl
            | some v =>
              dsimp only [backTo, MemberAt.next]
              split <;> rfl
          · intro j e entry _ _ _
            exact Routed.entry ok past run step live here found form ready made j e entry

theorem Routed.away (prior : Routed c.code m L f.act f.point)
    (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (past : Followed c env m L) (old : f.act ∈ m.store.acts)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (Routed c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have actual := ok.running past run
  rcases actual.2.1 noSite with role | ⟨v, role⟩
  · have frame : rowFrame? m (.strand t.id) = some f := by
      simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
    have free : L.owed f.act = none :=
      RunFrame.free (f := f) actual (by simp [SourcePt.inside, role])
    have plain : ∀ p, Routed c.code n (L.step c.code m (.strand t.id) n) f.act p := by
      intro p debt due
      have previous := Ledger.owedBefore old due
      rw [free] at previous
      cases previous
    have fresh : ∀ p b, b ∉ m.store.acts →
        Routed c.code n (L.step c.code m (.strand t.id) n) b p := by
      intro p b new_ debt due
      have absent : c.code.delivery f (n.members.drop m.members.length) b = none := by
        cases get : (n.members.drop m.members.length).lookup b.1 <;>
          simp [SiteCode.delivery, get, noSite]
      cases flow : flowOf c.code.base.params c.code.base.source f.point <;>
        simp [Ledger.step, Ledger.stepIn, live, frame, flow, new_, absent] at due
    apply StandingFrames.leadsAt_of_leadsTo
    refine own_execRow_finishes t.reach ?_ run.row
    cases known : c.code.base.source.fn? f.point.fn with
    | none => exact FollowedRefs.unknown_row (c := c.code) known trivial
    | some fn =>
      rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
      simp only [SiteCode.rowAt, noSite, role]
      have flows := SiteCode.plainFlows (code := c.code) (pt := f.point)
        (a := f.act) (prm := c.code.base.params) rfl ok.rows ok.texts known
      have eq : { f.point with caller := none } = f.point := by rw [← role]
      rw [eq] at flows
      exact flows.mono fun _ h => h.mono (fun p _ => plain p)
        (fun p _ b new_ _ => fresh p b new_) (fun _ h => h.elim)
  · by_cases last : f.point.phase = memberReturnPhase
    · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
      have member := (actual.1 v inside).1.hasMember ok.rows
      apply StandingFrames.leadsAt_of_leadsTo
      refine own_execRow_finishes t.reach ?_ run.row
      rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
      simp only [SiteCode.rowAt, noSite, role, member, last, beq_self_eq_true, ↓reduceIte]
      exact v.handBack_finishes f.act trivial
    · have same : ∀ p, (v.next p).inside = f.point.inside := by
        intro p
        rw [show f.point.inside = some v by simp [SourcePt.inside, role]]
        unfold MemberAt.next
        split
        · split <;> rfl
        · rfl
      rcases ReferenceControls.transfer ok tested actual
          (ReferenceControls.reached ok tested past run.live t (List.mem_of_find?_eq_some run.lookup)
            f (by unfold Strand.facing; rw [run.mode, run.frames]; exact List.mem_cons_self))
          run noSite role last with ⟨p, rfl, _⟩ | ⟨ends, rel, p, rfl, _⟩
      · exact prior.own past old run step live (.inl ⟨_, rfl⟩) (same p)
      · exact prior.own past old run step live (.inr (.inr ⟨_, _, _, rfl⟩)) (same p)

theorem Routed.reached (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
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
      have same : R.step c.code u source z = { R with opened := R.entered (flowOf c.code.base.params c.code.base.source) u source z } := by
        unfold Ledger.step Ledger.stepIn
        rw [ite_eq_left live, empty]
      rw [same]
      intro debt due
      obtain ⟨v, inside, site, mem, name, member, index, region, fn, found, outputs, away, pos,
        wait, dest⟩ :=
        prior debt due
      exact ⟨v, inside, site, mem, name, member, index, region, fn, found, outputs, away, pos,
        wait.beside before step live (by simp [empty]), dest⟩
    · intro g frame b p old other prior
      apply prior.move (c := c) old rfl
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
      | none => exact prior.away ok tested before old run step live here
      | some s =>
        have form := eq_of_beq (Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp ok.rows s (List.mem_of_find?_eq_some here))).1
        exact prior.site ok before old run step live here form

#print axioms Routed.reached

end ReferenceDelivery
end Kernel

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {v : MemberAt} {q : SourcePt}
  {ctl : Control SourcePt}

/-- Once the original edge has been hidden, keep its result at the
point of the actual recipient until the hand-back row executes. That row
hands the record back, since its target lies outside the member. -/
def Finished (code : SiteCode) (m : Machine SourcePt) (L : Ledger) (v : MemberAt) (a : ActId) : Prop :=
  ∀ d, L.owed a = some d → ∃ p, Receiver m a d p ∧
    ∀ r ∈ d.names, L.sends v a r = true ∧ RefersAsListed.Fits L a code p r

theorem Routed.exit (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase)
    (goes : Continues ctl)
    (edge : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
      w.nodeAt q ∈ w.reads.flowEdges (w.nodeAt f.point))
    (leaves : v.region.isPrefixOf q.pos = false) :
    Finished c.code n (L.step c.code m (.strand t.id) n) v f.act := by
  intro d due
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have route := Routed.reached ok tested past run.live t (List.mem_of_find?_eq_some run.lookup) f facing
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  have prior := Ledger.owedBefore alive due
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  obtain ⟨x, actual, s, mem, same, member, index, region, fn, found, names, outside, p, wait, dest⟩ :=
    route d prior
  cases Option.some.inj (inside.symm.trans actual)
  have before := ok.running past run
  obtain ⟨_, name, within, _⟩ := before.1 v inside
  obtain ⟨y, here, owner⟩ := before.2.2 d prior
  cases Option.some.inj (inside.symm.trans here)
  let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
  have flow : flowOf c.code.base.params c.code.base.source f.point = some w := by
    unfold flowOf
    rw [← name, ← same, found]
    rfl
  have checks := List.all_eq_true.mp ok.checks.transfers s mem
  rw [found, Option.any_some] at checks
  have closed : w.closed = true := (Bool.and_eq_true_iff.mp checks).1
  have trans : w.transfers s = true := (Bool.and_eq_true_iff.mp checks).2
  have start : member.region.isPrefixOf (w.nodeAt f.point).1 = true := by
    rw [region]
    exact List.isPrefixOf_iff_prefix.mpr within
  have stop : member.region.isPrefixOf (w.nodeAt q).1 = false := by
    rw [region]
    exact leaves
  refine ⟨p, wait.own past run step live goes, ?_⟩
  intro r out
  have writes : r ∈ w.reads.outputs member := by
    unfold w
    rw [RefFlow.of_reads, ← names]
    exact out
  obtain ⟨_, node, resume, record, target, allowed⟩ := listed.exitRecord past run step live away role
    ordinary flow closed trans (List.mem_of_getElem? index) writes (owner.2.1.symm ▸ out)
    start (edge w flow) stop
  refine ⟨?_, ?_⟩
  · unfold Ledger.sends
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (owner.2.1.symm ▸ out), (owner.2.2 r out).2⟩, ?_⟩
    rw [record, Option.any_some]
    exact outside _ allowed
  intro _ stays table lookup _
  cases Option.some.inj (lookup.symm.trans dest.1)
  have eq : node = w.nodeAt p := Option.some.inj (resume.symm.trans (dest.2.1 stays))
  unfold Ledger.now
  rw [record, ← eq]
  exact target

#print axioms Routed.exit

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {src : StepSource} {y : Strand SourcePt} {g : Frame SourcePt} {v : MemberAt}

/-- A nested delivery has a visible successor. It cannot overwrite a
result already at the enclosing member's hand-back point. -/
theorem noWriteAtExit (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (visible : c.code.visibleResume = true) (past : Followed c env m L)
    (step : stepAt c env m src = some n) (hy : y ∈ m.strands) (hg : g ∈ y.facing)
    (role : g.point.caller = some (.member v)) (last : g.point.phase = memberReturnPhase)
    (r : String) : ¬ Writes c.code m L src g.act r := by
  rintro ⟨f, w, d, frame, _, tag, _, _, due, owner, sends⟩
  obtain ⟨t, fs, store, evs, ctl, _, run, _⟩ := Followed.runningAt frame step
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have actual := ok.running past run
  have inside : f.point.inside = some w := by simp [SourcePt.inside, tag]
  obtain ⟨x, atPoint, direct⟩ := actual.2.2 d due
  cases Option.some.inj (inside.symm.trans atPoint)
  have bound := List.contains_iff_mem.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sends).1).1
  rw [direct.2.1] at bound
  have same := owner.trans (direct.2.2 r bound).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, q, wait, dest⟩ :=
    Routed.reached ok tested past run.live t (List.mem_of_find?_eq_some run.lookup) f facing d due
  have eq := wait.2 y hy g hg same
  exact dest.2.2 tested visible v (eq ▸ role) (eq ▸ last)

def AtExit (code : SiteCode) (m : Machine SourcePt) (L : Ledger) (a : ActId) (p : SourcePt) : Prop :=
  ∀ v, p.caller = some (.member v) → p.phase = memberReturnPhase → Finished code m L v a

theorem AtExit.beside (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (visible : c.code.visibleResume = true) (past : Followed c env m L)
    (step : stepAt c env m src = some n) (live : n.ended = none)
    (hy : y ∈ m.strands) (hg : g ∈ y.facing)
    (old : g.act ∈ m.store.acts) (other : ∀ f, rowFrame? m src = some f → g.act ≠ f.act)
    (prior : AtExit c.code m L g.act g.point) :
    AtExit c.code n (L.step c.code m src n) g.act g.point := by
  intro w tag last d due
  obtain ⟨p, wait, fits⟩ := prior w tag last d (Ledger.owedBefore old due)
  refine ⟨p, wait.beside past step live (fun f frame => (other f frame).symm), ?_⟩
  intro r mem
  have eq := keepsBeside (c := c) (n := n) old other
    (noWriteAtExit ok tested visible past step hy hg tag last r)
  refine ⟨?_, ?_⟩
  · unfold Ledger.sends
    rw [eq]
    exact (fits r mem).1
  intro calls ends table found closed
  unfold Ledger.now
  rw [eq]
  exact (fits r mem).2 calls ends table found closed

#print axioms AtExit.beside

end Kernel.ReferenceDelivery
