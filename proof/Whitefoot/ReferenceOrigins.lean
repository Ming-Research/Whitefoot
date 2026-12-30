import Whitefoot.ReferenceProgress

/-! # Where the writer of a pending binding started

A member keeps the same recipient through preparation and nested launches.
The source check below excludes the separate calling convention for a
statement that launches a call in its starter's activation.
-/

namespace Kernel

def SiteCode.localEntries (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    s.positions.all fun p => (posInfo fn p).all fun pi =>
      !callStatement code.base.params code.base.source pi.stmt

/-- An existing activation acquires no new obligation. A hand-back
may remove one, even when the strand continues with another frame. -/
theorem Ledger.owedBefore {code : SiteCode} {m n : Machine SourcePt} {src : StepSource}
    {L : Ledger} {a : ActId} {d : ReferenceDelivery} (old : a ∈ m.store.acts)
    (due : (L.step code m src n).owed a = some d) : L.owed a = some d := by
  unfold step stepIn at due
  split at due
  · split at due
    · exact due
    · split at due
      · simpa only [old, ↓reduceIte] using due
      · dsimp only at due
        rw [ite_eq_left old] at due
        unfold row at due
        split at due
        · split at due <;> exact due
        · split at due
          · split at due
            · split at due
              · simp only [deliver] at due
                split at due
                · cases due
                · exact due
              · exact due
            · exact due
          · exact due
  · exact due

def SourcePt.RunRole (pt : SourcePt) (code : SiteCode) : Prop :=
  code.siteAt pt = none → pt.caller = none ∨ ∃ v, pt.caller = some (.member v)

theorem MemberAt.runRole {v : MemberAt} {q : SourcePt} {code : SiteCode}
    (plain : q.caller = none) : (v.next q).RunRole code := by
  intro _
  unfold MemberAt.next
  rw [plain]
  split <;> exact .inr ⟨v, rfl⟩

def RunFrame (code : SiteCode) (L : Ledger) (a : ActId) (p : SourcePt) : Prop :=
  p.RunPoint code ∧ p.RunRole code ∧ ∀ d, L.owed a = some d →
    ∃ v, p.inside = some v ∧ v.DueTo a d d.recipient

namespace RunFrame

variable {code : SiteCode} {L : Ledger} {a : ActId} {pt q : SourcePt}
  {m n : Machine SourcePt} {src : StepSource}

theorem move (before : RunFrame code L a pt) (old : a ∈ m.store.acts)
    (point : q.RunPoint code) (role : q.RunRole code) (same : q.inside = pt.inside) :
    RunFrame code (L.step code m src n) a q := by
  refine ⟨point, role, ?_⟩
  intro d due
  obtain ⟨v, inside, sends⟩ := before.2.2 d (Ledger.owedBefore old due)
  exact ⟨v, same.trans inside, sends⟩

theorem beside (before : RunFrame code L a pt) (old : a ∈ m.store.acts) :
    RunFrame code (L.step code m src n) a pt :=
  before.move old before.1 before.2.1 rfl

theorem back (before : RunFrame code L a pt) (old : a ∈ m.store.acts)
    (plain : q.caller = none) :
    RunFrame code (L.step code m src n) a (backTo pt.inside q) := by
  apply before.move old
  · cases inside : pt.inside with
    | none =>
      intro v role
      simp [backTo, SourcePt.inside, plain] at role
    | some v => exact SourcePt.RunPoint.next (before.1 v inside).1 plain
  · cases pt.inside with
    | none => exact fun _ => .inl plain
    | some v => exact MemberAt.runRole plain
  · cases pt.inside with
    | none => simp [backTo, SourcePt.inside, plain]
    | some v =>
      simp only [backTo, MemberAt.next, plain]
      split <;> rfl

variable {c : Started SiteCode} {env : Env} {t : Strand SourcePt} {f : Frame SourcePt}
  {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
  {es : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
  {s : SourceSite} {fn : SourceFn}

/-- Read the index in the actual list of entries. In both schedules
this is the number used to allocate the first member activation. -/
theorem entries (before : RunFrame c.code L f.act f.point)
    (checks : ReferenceChecks c.code) (nested : c.code.nestedOutputs = true)
    (local_ : c.code.localEntries = true)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run)
    (made : s.positions.mapM
      (siteMember c.code.base.params c.code.base.source s fn f.point.inside f.act f.point.refs) = .ok es)
    (j : Nat) (e : SourcePt × Launch.Args) (entry : es[j]? = some e) :
    RunFrame c.code (L.step c.code m (.strand t.id) n) (f.origin ++ [(m.counts f.origin).started + j], 0)
      e.1 := by
  obtain ⟨p, source, created⟩ :=
    (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e entry
  obtain ⟨pi, info, ⟨called, _, _⟩ | own⟩ := RowReasons.siteMember_entry created
  · have all := List.all_eq_true.mp local_ s (List.mem_of_find?_eq_some here)
    rw [found, Option.any_some] at all
    have mem := List.mem_of_getElem? source
    simp only [SourceSite.solo, form, List.mem_map] at mem
    obtain ⟨q, pos, eq⟩ := mem
    have posP : p ∈ s.positions := by cases eq; exact pos
    have allowed := List.all_eq_true.mp all p posP
    simp [info, called] at allowed
  · obtain ⟨origin, due⟩ := checks.runOrigin nested past run step live entry here found form source info before.1
    rw [own]
    refine ⟨SourcePt.RunPoint.next origin rfl, MemberAt.runRole rfl, ?_⟩
    intro d owed
    have sends := (due d owed).2
    refine ⟨runMember s.fn fn f.point.inside f.act p pi (f.point.refs.map (·.1)), ?_, ?_⟩
    · unfold MemberAt.next
      split <;> rfl
    · rw [sends.1]
      exact sends

/-- Preparation keeps the starter and its recipient. The overlap
control additionally establishes the origin of each new frame. -/
theorem site {ctl : Control SourcePt} (before : RunFrame c.code L f.act f.point)
    (old : f.act ∈ m.store.acts) (checks : ReferenceChecks c.code)
    (nested : c.code.nestedOutputs = true) (local_ : c.code.localEntries = true)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (form : s.form = .run) :
    StandingFrames.LeadsAt (RunFrame c.code (L.step c.code m (.strand t.id) n)) f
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
      refine before.move old (before.1.prepare here form refs) ?_ rfl
      intro absent
      have present := RowReasons.relaunch_site here form refs
      rw [absent] at present
      cases present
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
          · apply before.back old
            rfl
          · intro j e entry _ _ _
            exact before.entries checks nested local_ past run step live here found form made j e entry

#print axioms entries
#print axioms site

end RunFrame
end Kernel

namespace Kernel

theorem MemberAt.RunOrigin.hasMember {v : MemberAt} {code : SiteCode}
    (origin : v.RunOrigin code) (rows : code.hasRunRows = true) :
    code.hasMember v = true := by
  obtain ⟨s, mem, name, member, inside, region, _⟩ := origin
  have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)).1
  simp only [SourceSite.solo, form, List.mem_map] at inside
  obtain ⟨p, pos, rfl⟩ := inside
  change p = v.region at region
  apply Bool.or_eq_true_iff.mpr
  exact .inl (List.any_eq_true.mpr ⟨s, mem, by simp [name, form, ← region, pos]⟩)

namespace RunFrame

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

theorem start (c : Started SiteCode) :
    StandingFrames.On (RunFrame c.code {}) (Machine.start c) := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  refine StandingFrames.at_run rfl fun g hg => ?_
  rw [List.mem_singleton.mp hg]
  show RunFrame c.code {} c.start.act (Code.entry c.code)
  refine ⟨fun v inside => ?_, fun _ => .inl c.code.entry_caller, fun _ due => by cases due⟩
  simp [SourcePt.inside, c.code.entry_caller] at inside

theorem free (before : RunFrame c.code L f.act f.point) (outer : f.point.inside = none) :
    L.owed f.act = none := by
  cases due : L.owed f.act with
  | none => rfl
  | some d =>
    obtain ⟨_, inside, _⟩ := before.2.2 d due
    rw [outer] at inside
    cases inside

/-- Keep the origin across an ordinary member edge, including an edge
that the interpreter redirects to the member's return phase. -/
theorem ordinary {v : MemberAt} (before : RunFrame c.code L f.act f.point)
    (old : f.act ∈ m.store.acts) (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source)
    (run : Launch.Running c env m t f fs store evs ctl)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase)
    (goes : (∃ p, ctl = .goto p) ∨ ∃ ends rel p, ctl = .scopeExit ends rel p) :
    StandingFrames.LeadsAt (RunFrame c.code (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  obtain ⟨origin, same, _⟩ := before.1 v inside
  have member := origin.hasMember rows
  obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
  rw [same] at found
  obtain ⟨q, transfer, plain, _⟩ :=
    RefersAsListed.memberRowEdge rows texts found run away role member ordinary goes
  have next := before.back (n := n) (src := .strand t.id) old plain
  rw [inside] at next
  rcases transfer with rfl | ⟨_, _, rfl⟩ <;> exact next

/-- Induction over the ledger history. For a step without a row the
ledger is unchanged. At sites the actual row supplies all new origins. -/
theorem along (past : Followed c env m L) (live : m.ended = none)
    (checks : ReferenceChecks c.code) (rows : c.code.hasRunRows = true)
    (nested : c.code.nestedOutputs = true) (local_ : c.code.localEntries = true)
    (away : ∀ {u v : Machine SourcePt} {R : Ledger}
      {st : Strand SourcePt} {g : Frame SourcePt} {rest : List (Frame SourcePt)}
      {out : Store} {events : List RowEvent} {control : Control SourcePt},
      Followed c env u R → RunFrame c.code R g.act g.point → g.act ∈ u.store.acts →
      Launch.Running c env u st g rest out events control →
      stepBy c env u st.id = some v → v.ended = none → c.code.siteAt g.point = none →
      StandingFrames.LeadsAt (RunFrame c.code (R.step c.code u (.strand st.id) v)) g
        (u.counts g.origin) u.store.acts (v.members.drop u.members.length) control) :
    StandingFrames.On (RunFrame c.code L) m := by
  induction past with
  | start => exact RunFrame.start c
  | @step u v R src before step ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    refine (StandingFrames.stepAtFrame (K' := RunFrame c.code (R.step c.code u src v))
      before.reached step (ih active) ?_ (fun _ _ _ _ old _ prior => prior.beside old)
      ?_).resolve_left (fun bad => bad live)
    · intro empty act p prior
      have same : R.step c.code u src v = R := by
        unfold Ledger.step Ledger.stepIn
        rw [ite_eq_left live, empty]
      rw [same]
      exact prior
    · intro g frame old prior id which st lookup out events control row
      subst src
      obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
        (n := v) step frame lookup row
      subst id
      cases here : c.code.siteAt g.point with
      | none => exact away before prior old run step live here
      | some s =>
        have form := eq_of_beq (Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp rows s (List.mem_of_find?_eq_some here))).1
        exact prior.site old checks nested local_ before run step live here form

#print axioms ordinary
#print axioms along

end RunFrame
end Kernel

namespace Kernel.RunFrame

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

private theorem plain {code : SiteCode} {p : SourcePt} {a : ActId}
    (role : p.caller = none) (free : L.owed a = none) : RunFrame code L a p := by
  refine ⟨?_, fun _ => .inl role, ?_⟩
  · intro v inside
    simp [SourcePt.inside, role] at inside
  · intro d due
    rw [free] at due
    cases due

private theorem liftControl {v : MemberAt} {own : ActId} {P F M : SourcePt → Prop}
    {reads : FnReads} {src : Source} {node : FlowNode}
    (now : ∀ q : SourcePt, q.caller = none → P (v.next q))
    (fresh : ∀ q : SourcePt, q.caller = none → F q)
    (flow : FlowRows.Flows reads src node ctl) :
    (v.control own ctl).LeadsTo P F M := by
  cases ctl <;> simp only [MemberAt.control, Control.LeadsTo, FlowRows.Flows] at flow ⊢
  all_goals first
    | exact now _ flow.1
    | exact fresh _ flow.1
    | exact ⟨now _ flow.1.1, fresh _ flow.2.1⟩
    | exact True.intro
    | skip
  refine ⟨now _ flow.1.1, ?_⟩
  intro e mem
  obtain ⟨x, hx, _⟩ := List.mem_map.mp mem
  exact (flow.2 x hx).elim

/-- A non-site row can enter a fresh function but cannot create
a member obligation. All continuations of a member use its own next. -/
theorem away (before : RunFrame c.code L f.act f.point) (old : f.act ∈ m.store.acts)
    (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source)
    (run : Launch.Running c env m t f fs store evs ctl) (live : n.ended = none)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (RunFrame c.code (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  apply StandingFrames.leadsAt_of_leadsTo
  refine own_execRow_finishes t.reach ?_ run.row
  cases known : c.code.base.source.fn? f.point.fn with
  | none => exact FollowedRefs.unknown_row (c := c.code) known trivial
  | some fn =>
    have frame : rowFrame? m (.strand t.id) = some f := by
      simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
    have fresh : ∀ q : SourcePt, q.caller = none → ∀ a, a ∉ m.store.acts →
        firstAmong (n.members.drop m.members.length) a = false →
        RunFrame c.code (L.step c.code m (.strand t.id) n) a q := by
      intro q role a new_ _
      apply plain role
      have absent : c.code.delivery f (n.members.drop m.members.length) a = none := by
        cases get : (n.members.drop m.members.length).lookup a.1 <;>
          simp [SiteCode.delivery, get, noSite]
      simp [Ledger.step, Ledger.stepIn, live, frame, flowOf, known, new_, absent]
    rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
    rcases before.2.1 noSite with role | ⟨v, role⟩
    · simp only [SiteCode.rowAt, noSite, role]
      have flows := SiteCode.plainFlows (code := c.code) (pt := f.point)
        (a := f.act) (prm := c.code.base.params) rfl rows texts known
      have eq : { f.point with caller := none } = f.point := by rw [← role]
      rw [eq] at flows
      refine flows.mono fun _ h => h.mono ?_ (fun q enter => fresh q enter.1) (fun _ h => h.elim)
      intro q lead
      have next := before.back (n := n) (src := .strand t.id) old lead.1
      simpa only [SourcePt.inside, role, backTo] using next
    · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
      have member := (before.1 v inside).1.hasMember rows
      simp only [SiteCode.rowAt, noSite, role, member, ↓reduceIte]
      split
      · exact v.handBack_finishes f.act trivial
      · refine v.row_finishes f.act (fun raw flow => liftControl (v := v) (own := f.act) (ctl := raw) ?_ fresh flow)
          (SiteCode.markingFlows (pt := f.point) (a := f.act) rows texts known)
        intro q plainQ
        have next := before.back (n := n) (src := .strand t.id) old plainQ
        rw [inside] at next
        exact next

theorem reached (past : Followed c env m L) (live : m.ended = none)
    (checks : ReferenceChecks c.code) (rows : c.code.hasRunRows = true)
    (nested : c.code.nestedOutputs = true) (local_ : c.code.localEntries = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source) :
    StandingFrames.On (RunFrame c.code L) m := by
  apply along past live checks rows nested local_
  intro u v R st g rest out events control _ prior old run _ active noSite
  exact prior.away old rows texts run active noSite

#print axioms reached

end Kernel.RunFrame
