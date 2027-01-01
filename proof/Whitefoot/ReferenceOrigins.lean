module

public import Whitefoot.ReferenceProgress

/-! # Where the writer of a pending binding started

A member keeps the same recipient through preparation and nested launches.
A statement that launches a call in its starter's activation, and an
iteration of a counted loop, hand nothing back.
-/

@[expose] public section


namespace Kernel

/-- A statement of a group that is a call binds no reference. It runs in the
activation that launched it. -/
def SiteCode.localEntries (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    s.positions.all fun p => (posInfo fn p).all fun pi =>
      !callStatement code.base.params code.base.source pi.stmt ||
        ((FnReads.of code.base.params code.base.source fn).outputs (.statement s.first p)).isEmpty

theorem SiteCode.localEntries.quiet {code : SiteCode} {s : SourceSite} {fn : SourceFn} {p : SPos} {pi : PosInfo}
    (local_ : code.localEntries = true) (mem : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn)
    (pos : p ∈ s.positions) (info : posInfo fn p = some pi)
    (called : callStatement code.base.params code.base.source pi.stmt = true) :
    (FnReads.of code.base.params code.base.source fn).outputs (.statement s.first p) = [] := by
  have all := List.all_eq_true.mp local_ s mem
  rw [found, Option.any_some] at all
  have one := List.all_eq_true.mp all p pos
  rw [info, Option.all_some, called, Bool.not_true, Bool.false_or] at one
  exact List.isEmpty_iff.mp one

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

/-- A member that hands nothing back owes nothing when it starts. -/
theorem Ledger.owesNothing {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {s : SourceSite} {fn : SourceFn} {member : SoloMember} {j : Nat} {e : SourcePt × Launch.Args}
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (source : s.solo[if s.form == .run then j else 0]? = some member)
    (quiet : (FnReads.of c.code.base.params c.code.base.source fn).outputs member = []) :
    (L.step c.code m (.strand t.id) n).owed (f.origin ++ [(m.counts f.origin).started + j], 0) = none := by
  rw [(Ledger.atLaunchEntry past run step live entry here found source).2.2.2.2, quiet]
  rfl

/-- Away from a site no new activation owes anything. -/
theorem Ledger.freshOwes {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {a : ActId}
    (run : Launch.Running c env m t f fs store evs ctl) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (new_ : a ∉ m.store.acts) :
    (L.step c.code m (.strand t.id) n).owed a = none := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have absent : c.code.delivery f (n.members.drop m.members.length) a = none := by
    cases get : (n.members.drop m.members.length).lookup a.1 <;>
      simp [SiteCode.delivery, get, away]
  cases flow : flowOf c.code.base.params c.code.base.source f.point <;>
    simp [Ledger.step, Ledger.stepIn, live, frame, flow, new_, absent]

/-- A frame keeps the source of its member and its recipient. A frame
outside any member owes nothing. -/
def RunFrame (code : SiteCode) (L : Ledger) (a : ActId) (p : SourcePt) : Prop :=
  p.RunPoint code ∧ ∀ d, L.owed a = some d →
    ∃ v, p.inside = some v ∧ v.DueTo a d d.recipient

namespace RunFrame

variable {code : SiteCode} {L : Ledger} {a : ActId} {pt q : SourcePt}
  {m n : Machine SourcePt} {src : StepSource}

theorem move (before : RunFrame code L a pt) (old : a ∈ m.store.acts)
    (point : q.RunPoint code) (same : q.inside = pt.inside) :
    RunFrame code (L.step code m src n) a q := by
  refine ⟨point, ?_⟩
  intro d due
  obtain ⟨v, inside, sends⟩ := before.2 d (Ledger.owedBefore old due)
  exact ⟨v, same.trans inside, sends⟩

theorem beside (before : RunFrame code L a pt) (old : a ∈ m.store.acts) :
    RunFrame code (L.step code m src n) a pt :=
  before.move old before.1 rfl

/-- Nothing owed needs no record of a recipient. -/
theorem quiet (point : q.RunPoint code) (free : L.owed a = none) : RunFrame code L a q :=
  ⟨point, fun d due => by rw [free] at due; cases due⟩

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
    | none => simp [backTo, SourcePt.inside, plain]
    | some v =>
      simp only [backTo, MemberAt.next, plain]
      split <;> rfl

/-- Every row of a member goes on inside it, also to the launch of a loop. -/
theorem onward {v : MemberAt} {reads : FnReads} {node : FlowNode} (before : RunFrame code L a pt)
    (old : a ∈ m.store.acts) (inside : pt.inside = some v) (lead : reads.Onward node q)
    (name : v.fn = reads.f.name) : RunFrame code (L.step code m src n) a (v.next q) :=
  have point := SourcePt.RunPoint.onward (before.1 v inside).1 lead name
  before.move old point.1 (point.2.trans inside.symm)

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
  obtain ⟨pi, info, ⟨called, _, shape⟩ | own⟩ := RowReasons.siteMember_entry created
  · have mem := List.mem_of_getElem? source
    simp only [SourceSite.solo, form, List.mem_map] at mem
    obtain ⟨q, pos, eq⟩ := mem
    have posP : p ∈ s.positions := by cases eq; exact pos
    rw [shape]
    exact .quiet (.outer rfl) (Ledger.owesNothing past run step live entry here found
      (by simpa only [form, beq_self_eq_true, ↓reduceIte] using source)
      (SiteCode.localEntries.quiet local_ (List.mem_of_find?_eq_some here) found posP info called))
  · obtain ⟨origin, due⟩ := checks.runOrigin nested past run step live entry here found form source info before.1
    rw [own]
    refine ⟨SourcePt.RunPoint.next origin rfl, ?_⟩
    intro d owed
    have sends := (due d owed).2
    refine ⟨runMember s.fn fn f.point.inside f.act p pi (f.point.refs.map (·.1)), ?_, ?_⟩
    · unfold MemberAt.next
      split <;> rfl
    · rw [sends.1]
      exact sends

/-- Preparation keeps the starter and its recipient. The launch of a group or
of a loop additionally establishes the origin of each new frame. -/
theorem site {ctl : Control SourcePt} (before : RunFrame c.code L f.act f.point)
    (old : f.act ∈ m.store.acts) (checks : ReferenceChecks c.code)
    (nested : c.code.nestedOutputs = true) (local_ : c.code.localEntries = true)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) :
    StandingFrames.LeadsAt (RunFrame c.code (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  refine SiteCode.siteMoves run here (fun refs form _ => before.move old (before.1.prepare here form refs) rfl) ?_ ?_
  · intro fn es cells q found form _ made eq plain
    subst eq
    exact ⟨before.back old plain, fun j e entry =>
      before.entries checks nested local_ past run step live here found form made j e entry⟩
  · intro fn es cells pi a found form info eq
    subst eq
    have solo := SourceSite.solo_loop form
    have origin := checks.loopOrigin (List.mem_of_find?_eq_some here) found solo info f.point.inside f.act
      (f.point.refs.map (·.1))
    have other : (s.form == .run) = false := beq_eq_false_iff_ne.mpr form
    refine ⟨before.back old rfl, fun j e entry shape => ?_⟩
    rw [shape]
    exact .quiet (.next origin.2 rfl) (Ledger.owesNothing past run step live entry here found
      (by simp only [solo, other, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero]) origin.1)

#print axioms entries
#print axioms site

/-- Outside any member a frame owes nothing. -/
theorem free {f : Frame SourcePt} (before : RunFrame code L f.act f.point) (outer : f.point.inside = none) :
    L.owed f.act = none := by
  cases due : L.owed f.act with
  | none => rfl
  | some d =>
    obtain ⟨_, inside, _⟩ := before.2 d due
    rw [outer] at inside
    cases inside

end RunFrame
end Kernel

namespace Kernel

/-- Source checks used to recover the writer and its direct owner
without an assumption about the waiting machine's store. -/
structure ReferenceRun (code : SiteCode) : Prop where
  checks : ReferenceChecks code
  source : ReferenceSource code
  nested : code.nestedOutputs = true
  localEntries : code.localEntries = true

/-- Induction over the ledger history. For a step without a row the
ledger is unchanged. At sites the actual row supplies all new origins. A row
away from a site creates no member obligation. -/
theorem RunFrame.reached {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (ok : ReferenceRun c.code) (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On (RunFrame c.code L) m := by
  induction past with
  | start =>
    intro y hy
    rw [List.mem_singleton.mp hy]
    refine StandingFrames.at_run rfl fun g hg => ?_
    rw [List.mem_singleton.mp hg]
    show RunFrame c.code {} c.start.act (Code.entry c.code)
    exact .quiet (.outer (by simp [SourcePt.inside, c.code.entry_caller])) rfl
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
      have same : R.step c.code u src v =
          { R with opened := R.entered (flowOf c.code.base.params c.code.base.source) u src v } := by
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
      | some s => exact prior.site old ok.checks ok.nested ok.localEntries before run step live here
      | none =>
        refine ok.source.moves before run step live here ?_ ?_ ?_
        · intro outer q none_
          exact prior.move old (.outer none_) (none_.trans outer.symm)
        · intro w fn raw role _ source q lead _
          have name : fn.name = g.point.fn := by simpa using List.find?_some source.known
          exact prior.onward old (by simp [SourcePt.inside, role]) lead (source.name.trans name.symm)
        · intro q a plain new_ _
          exact .quiet (.outer (by simp [SourcePt.inside, plain])) (Ledger.freshOwes run live here new_)

#print axioms RunFrame.reached

namespace ReferenceRun

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}

theorem running (ok : ReferenceRun c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) :
    RunFrame c.code L f.act f.point := by
  apply RunFrame.reached ok past run.live t (List.mem_of_find?_eq_some run.lookup) f
  unfold Strand.facing
  rw [run.mode, run.frames]
  exact List.mem_cons_self

/-- What the ledger step of a hand-back leaves. Only the immediate receiver
can get a header or a record. The lifetime filter is still observable in
this statement. -/
structure Returned (m : Machine SourcePt) (L after : Ledger)
    (v : MemberAt) (own : ActId) (d : ReferenceDelivery) : Prop where
  owner : v.DueTo own d d.recipient
  cleared : after.owed own = none
  kept : ∀ a ∈ m.store.acts, after.owed a = if a = own then none else L.owed a
  record : ∀ a ∈ m.store.acts, ∀ r,
    after.refs a r = if a = d.recipient ∧ L.sends v own r = true then L.refs own r else L.refs a r
  headers : ∀ a ∈ m.store.acts, ∀ k, after.headers a k =
    if a = d.recipient ∧ L.sendsHeader v own a k = true then L.headers own k else L.headers a k

/-- What its row leaves in the store, without an accumulation that would
redirect the bindings. -/
structure Stored (m : Machine SourcePt) (store : Store) (v : MemberAt) (own : ActId)
    (d : ReferenceDelivery) : Prop where
  read : ∀ r ∈ d.names, (m.store.root? (.binding own r)).isSome = true
  binding : ∀ a r, store.root? (.binding a r) =
    if a = d.recipient ∧ v.delivers own m.store r = true then m.store.root? (.binding own r)
    else m.store.root? (.binding a r)

theorem returned {d : ReferenceDelivery} (ok : ReferenceRun c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (last : f.point.phase = memberReturnPhase) (due : L.owed f.act = some d) :
    Followed c env n (L.step c.code m (.strand t.id) n) ∧
      Returned m L (L.step c.code m (.strand t.id) n) v f.act d ∧
      (c.code.noAccumulations = true → Stored m store v f.act d) := by
  have before := ok.running past run
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  obtain ⟨origin, same, _⟩ := before.1 v inside
  have member := ok.source.held past run away role
  obtain ⟨w, atPoint, owner⟩ := before.2 d due
  cases Option.some.inj (inside.symm.trans atPoint)
  obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
  have flow : flowOf c.code.base.params c.code.base.source f.point =
      some (RefFlow.of (.of c.code.base.params c.code.base.source fn)) := by
    unfold flowOf
    rw [← same, found]
    rfl
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
  have record := fun a (ha : a ∈ m.store.acts) =>
    Ledger.atReturn live frame flow away role member last due ha
  refine ⟨.step (s := .strand t.id) past step,
    ⟨owner, ?_, fun a ha => (record a ha).1, ?_, ?_⟩, fun clean => ?_⟩
  · simpa using (record f.act alive).1
  · intro a ha r
    have test : (a = v.owner f.act r ∧ L.sends v f.act r = true) ↔
        (a = d.recipient ∧ L.sends v f.act r = true) := by
      by_cases mem : r ∈ d.names
      · rw [(owner.2.2 r mem).1]
      · simp [Ledger.sends, owner.2.1, mem]
    rw [(record a ha).2.1 r]
    simp [test]
  · intro a ha k
    rw [(record a ha).2.2 k]
    by_cases sameAct : a = d.recipient
    · simp [sameAct]
    · have no : L.sendsHeader v f.act a k ≠ true := by
        intro sent
        obtain ⟨r, mem, test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp sent).2
        have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
        exact sameAct (eq.trans (owner.2.2 r (owner.2.1 ▸ mem)).1)
      simp [sameAct, no]
  · have direct := SiteCode.noAccumulations.direct clean past run.lookup v f.act
      (v.bound.filter fun r => (Place.binding f.act r).outsideCopies)
    have lookup := MemberAt.handBack_lookup direct row
    refine ⟨fun r mem => (lookup d.recipient r).1 (owner.2.1.symm ▸ mem) (owner.2.2 r mem).2, fun a r => ?_⟩
    have test : (a = v.owner f.act r ∧ v.delivers f.act m.store r = true) ↔
        (a = d.recipient ∧ v.delivers f.act m.store r = true) := by
      by_cases mem : r ∈ d.names
      · rw [(owner.2.2 r mem).1]
      · simp [MemberAt.delivers, owner.2.1, mem]
    rw [(lookup a r).2]
    simp [test]

/-- Both facts quantify over arbitrary histories of the given code,
including any interleaving of its nested members. -/
def Histories (code : SiteCode) : Prop :=
  ∀ {start : EntryStart} {formed : start.Formed} {env : Env} {m : Machine SourcePt} {L : Ledger},
    let c : Started SiteCode := ⟨code, start, formed⟩
    Followed c env m L → m.ended = none →
    StandingFrames.On (RunFrame code L) m ∧
      ∀ {n : Machine SourcePt} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
        {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {d : ReferenceDelivery},
        Launch.Running c env m t f fs store evs ctl → stepBy c env m t.id = some n → n.ended = none →
        code.siteAt f.point = none → f.point.caller = some (.member v) →
        f.point.phase = memberReturnPhase → L.owed f.act = some d →
        Returned m L (L.step code m (.strand t.id) n) v f.act d ∧
          (code.noAccumulations = true → Stored m store v f.act d)

theorem histories {code : SiteCode} (ok : ReferenceRun code) : Histories code := by
  intro start formed env m L c past live
  refine ⟨RunFrame.reached ok past live, ?_⟩
  intro n t f fs store evs ctl v d run step active away role last due
  exact (ok.returned past run step active away role last due).2

#print axioms histories

end ReferenceRun
end Kernel

namespace Kernel.ReferenceRun

theorem listedAway {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (ok : ReferenceRun c.code)
    (before : Followed c env m L) (listed : RefersAsListed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) (step : stepBy c env m t.id = some n)
    (active : n.ended = none) (away : c.code.siteAt f.point = none)
    (returns : ∀ {v : MemberAt} {d : ReferenceDelivery}, f.point.caller = some (.member v) →
      f.point.phase = memberReturnPhase → L.owed f.act = some d →
      ∀ name ∈ d.names, L.sends v f.act name = true ∧
        ∀ y ∈ m.strands, ∀ g ∈ y.facing, g.act = d.recipient →
          RefersAsListed.Fits L f.act c.code g.point name) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have actual := ok.running before run
  have outside : f.point.inside = none → RefersAsListed c env n (L.step c.code m (.strand t.id) n) := fun outer =>
    listed.outerStep ok.source before run step active away outer (RunFrame.free (f := f) actual outer)
  rcases (ok.source.goodAt before run).roles away with role | ⟨_, role, _⟩ | ⟨v, role, member, _⟩
  · exact outside (by simp [SourcePt.inside, role])
  · exact outside (by simp [SourcePt.inside, role])
  · by_cases last : f.point.phase = memberReturnPhase
    · have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
      apply listed.memberReturn before run step active away role member last (actual.1 v inside).1
      intro d due
      obtain ⟨w, atPoint, owner⟩ := actual.2 d due
      cases Option.some.inj (inside.symm.trans atPoint)
      exact ⟨owner, returns role last due⟩
    · exact listed.memberStep ok.source before run step active away role last

/-- Isolate the two obligations at a successful writer return. Ordinary
rows, launch, and returns without a debt need neither. -/
theorem listedOfReturns {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (ok : ReferenceRun c.code)
    (past : Followed c env m L) (live : m.ended = none)
    (returns : ∀ {u n : Machine SourcePt} {R : Ledger}
      {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
      {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}
      {d : ReferenceDelivery},
      Followed c env u R → RefersAsListed c env u R →
      Launch.Running c env u t f fs store evs ctl → stepBy c env u t.id = some n →
      n.ended = none → c.code.siteAt f.point = none → f.point.caller = some (.member v) →
      f.point.phase = memberReturnPhase → R.owed f.act = some d →
      ∀ name ∈ d.names, R.sends v f.act name = true ∧
        ∀ y ∈ u.strands, ∀ g ∈ y.facing, g.act = d.recipient →
          RefersAsListed.Fits R f.act c.code g.point name) : RefersAsListed c env m L := by
  apply past.listedOfRows live (ok.checks.siteSteps ok.source)
  intro u n R t f fs store evs ctl before listed run step active away
  apply ok.listedAway before listed run step active away
  intro v d role last due
  exact returns before listed run step active away role last due

#print axioms listedOfReturns

end Kernel.ReferenceRun
