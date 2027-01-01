module

public import Whitefoot.ReferencePending
public import Whitefoot.ReferenceOutputs
public import Whitefoot.RowReasons.Sites

/-! # A frame's input while members run

The all-name relation is sufficient at sites without outputs. At a site
with a writer a name can instead be pending at its starter or unused in
a member. Neither exception supplies a launch input.
-/

@[expose] public section


namespace Kernel

open ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {a : ActId} {pt : SourcePt} {r : String} {s : SourceSite} {w : RefFlow}

/-- Track a copy, including its captured values, from an indexed member
entry through steps preserving its record. -/
inductive InheritedReference (c : Started SiteCode) (env : Env) (r : String) :
    Machine SourcePt → Ledger → ActId → SoloMember → Option LastBound → Prop
  | entry {m n : Machine SourcePt} {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt}
      {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
      {es : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
      {j : Nat} {e : SourcePt × Launch.Args} {site : SourceSite} {fn : SourceFn} {member : SoloMember}
      (past : Followed c env m L)
      (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
      (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
      (here : c.code.siteAt f.point = some site)
      (found : c.code.base.source.fn? site.fn = some fn)
      (source : site.solo[if site.form == .run then j else 0]? = some member) :
      InheritedReference c env r n (L.step c.code m (.strand t.id) n)
        (f.origin ++ [(m.counts f.origin).started + j], 0) member
        ((L.atLaunch c.code.base.params c.code.base.source f).refs f.act r)
  | keep {m n : Machine SourcePt} {L : Ledger} {a : ActId} {member : SoloMember}
      {input : Option LastBound} {src : StepSource}
      (before : InheritedReference c env r m L a member input)
      (step : stepAt c env m src = some n)
      (same : (L.step c.code m src n).refs a r = L.refs a r) :
      InheritedReference c env r n (L.step c.code m src n) a member input

theorem InheritedReference.record {member : SoloMember} {input : Option LastBound}
    (h : InheritedReference c env r m L a member input) : L.refs a r = input := by
  induction h with
  | entry past run step live entry here found source =>
    exact congrFun (Ledger.atLaunchEntry past run step live entry here found source).2.1 r
  | keep _ _ same ih => exact same.trans ih

/-- A stale copy is confined to a member. A run starter must account for
all its names before passing its records to new activations. -/
def UnusedAt (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (L : Ledger)
    (a : ActId) (pt : SourcePt) (w : RefFlow) (r : String) : Prop :=
  ∃ member v input, InheritedReference c env r m L a member input ∧
    pt.inside = some v ∧ v.keeps r = false ∧ pt.pos ∈ member.positions w.reads.f ∧
    w.reads.untouched c.code.sites member r = true ∧ w.reads.copyStable member r = true ∧
    pt.caller = some (.member v) ∧ v.region = pt.pos

theorem UnusedAt.noRun (unused : UnusedAt c env m L a pt w r)
    (here : c.code.siteAt pt = some s) (form : s.form = .run) : False := by
  obtain ⟨_, v, _, _, _, _, _, _, _, role, region⟩ := unused
  have data := List.find?_some here
  simp only [form, role, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at data
  exact data.2.2 (region.trans data.1.2.symm)

theorem UnusedAt.excludes (unused : UnusedAt c env m L a pt w r) :
    r ∉ usedRefs w.reads.f [pt.pos] ∧ (∀ dest t,
      (w.reads.stepAt w.names (w.nodeAt pt)).forms.lookup dest = some t →
      t.base?.bind (through? w.reads.f pt.pos) ≠ some r) ∧
    (∀ v, pt.inside = some v → r ∉ v.bound) ∧
    (∀ site, c.code.siteAt pt = some site → r ∉ usedRefs w.reads.f site.positions) := by
  have guard : ∀ site, c.code.siteAt pt = some site → site.form ≠ .run :=
    fun _ here form => unused.noRun here form
  obtain ⟨member, v, _, _, inside, keeps, pos, safe, _⟩ := unused
  obtain ⟨use, through, nested⟩ := FnReads.untouched.at_position safe pos
  refine ⟨use, through w.names (w.nodeAt pt).2, ?_, ?_⟩
  · intro y role mem
    cases Option.some.inj (inside.symm.trans role)
    simp [MemberAt.keeps, mem] at keeps
  · intro site here
    have data := List.find?_some here
    simp only [Bool.and_eq_true, beq_iff_eq] at data
    exact nested site (List.mem_of_find?_eq_some here) data.1.2 (fun form => (guard site here form).elim)

/-- The pending case is witnessed by an actual launch interval. It
cannot be invoked merely because a frame faces a later statement. -/
def ListedFrame (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (L : Ledger)
    (act : ActId) (point : SourcePt) : Prop :=
  point.Rooted ∧
    ((∀ b, point.caller ≠ some (.call b)) →
    (∀ v, point.caller = some (.member v) → point.phase ≠ memberReturnPhase) →
    ∀ flow, flowOf c.code.base.params c.code.base.source point = some flow → flow.closed = true →
    ∀ name, (L.now flow.reads act name).target ∈ flow.at_ (flow.nodeAt point) name ∨
      (∃ writer d u input, ReferenceDelivery.Pending c env name m L writer d u input ∧ d.recipient = act) ∨
      UnusedAt c env m L act point flow name)

def RefersAsListed (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (L : Ledger) : Prop :=
  StandingFrames.On (ListedFrame c env m L) m

theorem RefersAsListed.of_all
    (all : StandingFrames.On (FollowedRefs.Listed c.code.base.params c.code.base.source L) m) :
    RefersAsListed c env m L := by
  intro y hy g hg
  obtain ⟨rooted, listed⟩ := all y hy g hg
  exact ⟨rooted, fun calls ends flow found closed name => .inl (listed calls ends flow found closed name)⟩

theorem RefersAsListed.start (c : Started SiteCode) (env : Env) :
    RefersAsListed c env (Machine.start c) {} :=
  .of_all (initialListed c)

/-- Only a delivery to this name can replace its input while the frame
stands still. A writer that takes its own step must still be on its
stack if it did not deliver. -/
theorem ListedFrame.standing {src : StepSource} (before : ListedFrame c env m L a pt)
    (step : stepAt c env m src = some n) (live : n.ended = none)
    (same : ∀ name, ¬Writes c.code m L src a name →
      (L.step c.code m src n).refs a name = L.refs a name)
    (delivery : (∀ b, pt.caller ≠ some (.call b)) →
      (∀ v, pt.caller = some (.member v) → pt.phase ≠ memberReturnPhase) →
      ∀ flow, flowOf c.code.base.params c.code.base.source pt = some flow →
      flow.closed = true → ∀ name, Writes c.code m L src a name →
      ((L.step c.code m src n).now flow.reads a name).target ∈ flow.at_ (flow.nodeAt pt) name)
    (continues : ∀ name writer d u input, ReferenceDelivery.Pending c env name m L writer d u input →
      d.recipient = a → ¬Writes c.code m L src a name →
      ∀ f, rowFrame? m src = some f → f.act = writer →
        (∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase) ∧
        ∃ post, n.strand? u = some post ∧ writer ∈ Stack post) :
    ListedFrame c env n (L.step c.code m src n) a pt := by
  refine ⟨before.1, fun calls ends flow found closed name => ?_⟩
  by_cases writes : Writes c.code m L src a name
  · exact .inl (delivery calls ends flow found closed name writes)
  have kept := same name writes
  rcases before.2 calls ends flow found closed name with ok | ⟨b, d, u, x, pending, eq⟩ | unused
  · left
    unfold Ledger.now
    rw [kept]
    exact ok
  · have apart : ¬Writes c.code m L src d.recipient name := by rw [eq]; exact writes
    exact .inr (.inl ⟨b, d, u, x, pending.during step live apart
      (continues name b d u x pending eq writes), eq⟩)
  · obtain ⟨member, v, x, inherited, rest⟩ := unused
    exact .inr (.inr ⟨member, v, x, inherited.keep step kept, rest⟩)

theorem RefersAsListed.noRow {src : StepSource} (before : RefersAsListed c env m L)
    (past : Followed c env m L) (step : stepAt c env m src = some n)
    (live : n.ended = none) (empty : rowFrame? m src = none) :
    RefersAsListed c env n (L.step c.code m src n) := by
  refine (StandingFrames.stepAtFrame (K := ListedFrame c env m L)
    (K' := ListedFrame c env n (L.step c.code m src n)) past.reached step before
    (fun _ act p h => ?_) (fun _ frame => by rw [empty] at frame; contradiction)
    (fun _ frame => by rw [empty] at frame; contradiction)).resolve_left (fun bad => bad live)
  apply h.standing step live
  · intro name _
    unfold Ledger.step Ledger.stepIn Ledger.stepFrame
    rw [ite_eq_left live, empty]
  · rintro _ _ _ _ _ _ ⟨_, _, _, frame, _⟩
    rw [empty] at frame
    contradiction
  · intro _ _ _ _ _ _ _ _ _ frame
    rw [empty] at frame
    contradiction

#print axioms RefersAsListed.start
#print axioms RefersAsListed.noRow

theorem RefersAsListed.launchInput (listed : RefersAsListed c env m L)
    {g : Frame SourcePt} (launch : LaunchingAt c env m g) (site : c.code.siteAt g.point = some s)
    {x : String × List (Option ResolvedPlace)} (mem : x ∈ c.code.outerReferences s) :
    g.point.Rooted ∧ ∀ flow, flowOf c.code.base.params c.code.base.source g.point = some flow →
      flow.closed = true → (L.now flow.reads g.act x.1).target ∈ flow.at_ (flow.nodeAt g.point) x.1 := by
  obtain ⟨y, _, _, _, present, _, mode, ⟨fs, frames⟩, _⟩ := launch.site
  have hg : g ∈ y.facing := by
    unfold Strand.facing
    rw [mode, frames]
    exact List.mem_cons_self
  obtain ⟨rooted, names⟩ := listed y (List.mem_of_find?_eq_some present) g hg
  refine ⟨rooted, ?_⟩
  intro flow found closed
  obtain ⟨fn, _, calls, ends⟩ := siteNode site rooted flow
  rcases names calls ends flow found closed x.1 with ok | ⟨_, d, _, _, pending, recipient⟩ | unused
  · exact ok
  · exact (pending.not_launching launch recipient.symm).elim
  · have absent := unused.excludes.2.2.2 s site
    unfold flowOf at found
    rw [← fn] at found
    cases get : c.code.base.source.fn? s.fn with
    | none => simp [get] at found
    | some f =>
      simp only [get, Option.map_some, Option.some.injEq] at found
      subst flow
      rw [RefFlow.of_reads] at absent
      cases solo : s.solo with
      | nil => simp [SiteCode.outerReferences, get, solo] at mem
      | cons member rest =>
        simp only [SiteCode.outerReferences, get, solo] at mem
        obtain ⟨name, used, rfl⟩ := List.mem_map.mp mem
        exact (absent (List.mem_filter.mp used).1).elim

theorem Followed.listedWithoutOutputs (past : Followed c env m L) (live : m.ended = none)
    (quiet : c.code.NoOutputs)
    (sites : ∀ site ∈ c.code.sites, site.KeepsReferences c.code.base.params c.code.base.source)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source) :
    RefersAsListed c env m L :=
  .of_all ((referencesListed quiet sites texts past).2 live)

namespace RefersAsListed

variable {f : Frame SourcePt} {t : Strand SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

/-- Recover the actual running frame for a row of the frame induction.
In particular, the entry index in LeadsAt refers to this strand's launch. -/
theorem runningRow {id : StrandId} (step : stepBy c env m id = some n)
    (frame : rowFrame? m (.strand id) = some f) (lookup : m.strand? id = some t)
    (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    t.id = id ∧ ∃ rest, Launch.Running c env m t f rest store evs ctl := by
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  have eq := Option.some.inj (look.symm.trans lookup)
  subst x
  have key := strand?_id lookup
  refine ⟨key, ?_⟩
  cases empty : t.pending with
  | cons => simp [rowFrame?, lookup, empty] at frame
  | nil =>
    cases mode : t.mode <;> try simp [rowFrame?, lookup, empty, mode] at frame
    cases frames : t.frames with
    | nil => simp [frames] at frame
    | cons g rest =>
      have head : g = f := by simpa [frames] using frame
      subst g
      exact ⟨rest, live, by rw [key]; exact lookup, active, room, empty, mode, frames, row⟩

/-- In a row step, check other activations only at points actually
present before the step. The executing frame and the new activations
use the exact control returned by the row. -/
theorem rowStep {src : StepSource} (listed : RefersAsListed c env m L)
    (past : Followed c env m L) (step : stepAt c env m src = some n) (live : n.ended = none)
    (other : ∀ g, rowFrame? m src = some g →
      ∀ y ∈ m.strands, ∀ h ∈ y.facing, h.act ∈ m.store.acts → h.act ≠ g.act →
        ListedFrame c env n (L.step c.code m src n) h.act h.point)
    (own : ∀ (st : Strand SourcePt) g rest out events control, src = .strand st.id →
      Launch.Running c env m st g rest out events control → stepBy c env m st.id = some n →
      StandingFrames.LeadsAt (ListedFrame c env n (L.step c.code m src n)) g
        (m.counts g.origin) m.store.acts (n.members.drop m.members.length) control) :
    RefersAsListed c env n (L.step c.code m src n) := by
  cases existsFrame : rowFrame? m src with
  | none => exact listed.noRow past step live existsFrame
  | some active =>
    let present := fun (a : ActId) (p : SourcePt) =>
      ∃ y ∈ m.strands, ∃ h ∈ y.facing, h.act = a ∧ h.point = p
    have on : StandingFrames.On present m := fun y hy h hh => ⟨y, hy, h, hh, rfl, rfl⟩
    refine (StandingFrames.stepAtFrame (K' := ListedFrame c env n (L.step c.code m src n))
      past.reached step on (fun empty => by rw [existsFrame] at empty; contradiction)
      (fun g frame act p alive apart here => ?_)
      (fun g frame _ _ id which st lookup out events control row => ?_)).resolve_left
        (fun bad => bad live)
    · obtain ⟨y, hy, h, hh, rfl, rfl⟩ := here
      exact other g frame y hy h hh alive apart
    · subst src
      obtain ⟨key, rest, run⟩ := runningRow (c := c) (env := env) (id := id) (n := n)
        step frame lookup row
      exact own st g rest out events control (by rw [key]) run (by rw [key]; exact step)

#print axioms rowStep

/-- No other frame needs a new input when the row goes on locally
or starts a nested group. A pending writer may itself be that starter. -/
theorem besideContinuation (before : ListedFrame c env m L a pt) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase)
    (goes : ReferenceDelivery.Continues ctl)
    (alive : a ∈ m.store.acts) (other : a ≠ f.act) :
    ListedFrame c env n (L.step c.code m (.strand t.id) n) a pt := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  refine before.standing (src := .strand t.id) step live ?_ ?_ ?_
  · intro name apart
    exact keepsBeside (c := c) alive (by
      intro g eq
      cases Option.some.inj (frame.symm.trans eq)
      exact other) apart
  · rintro _ _ _ _ _ _ ⟨g, v, _, eq, _, role, _, last, _⟩
    cases Option.some.inj (frame.symm.trans eq)
    exact (ends v role last).elim
  · intro name writer d u input pending _ _ g eq same
    cases Option.some.inj (frame.symm.trans eq)
    have id := pending.facts.2.1.writerId past.reached run.lookup run.frames same
    refine ⟨ends, ?_⟩
    rw [← id, ← same]
    exact staysOnStack run step goes

#print axioms besideContinuation

/-- An output must reach the frame that actually receives it. The
continuation of an enclosing member can itself be a hidden exit. -/
def Fits (L : Ledger) (writer : ActId) (code : SiteCode) (p : SourcePt) (name : String) : Prop :=
  (∀ b, p.caller ≠ some (.call b)) →
  (∀ v, p.caller = some (.member v) → p.phase ≠ memberReturnPhase) →
  ∀ flow, flowOf code.base.params code.base.source p = some flow → flow.closed = true →
    (L.now flow.reads writer name).target ∈ flow.at_ (flow.nodeAt p) name

/-- At the return row, consume precisely the writer's pending names.
The source exit supplies the input at the recipient, and the lifetime
check is on the actual binding, including all of its support places. -/
theorem returnStep {v : MemberAt} (listed : RefersAsListed c env m L)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (flow : flowOf c.code.base.params c.code.base.source f.point = some w)
    (direct : v.Direct f.act t.reach (v.bound.filter fun x => (Place.binding f.act x).outsideCopies))
    (outputs : ∀ d, L.owed f.act = some d → v.bound = d.names ∧
      ∀ name ∈ d.names, v.owner f.act name = d.recipient ∧
        (Place.binding f.act name).outsideCopies = true ∧
        (∀ value, m.store.root? (.binding f.act name) = some value →
          ∀ p ∈ value.places, ∀ x, p.root ≠ .binding f.act x) ∧
        ∀ y ∈ m.strands, ∀ g ∈ y.facing, g.act = d.recipient → Fits L f.act c.code g.point name) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
  have ret := own_execRow_finishes t.reach
    (v.handBack_finishes f.act (Q := fun k => k = .ret []) rfl) row
  refine listed.rowStep past (src := .strand t.id) step live ?_ ?_
  · intro active atRow y hy g hg alive other
    cases Option.some.inj (frame.symm.trans atRow)
    refine (listed y hy g hg).standing (src := .strand t.id) step live ?_ ?_ ?_
    · intro name apart
      exact keepsBeside (c := c) alive (by
        intro z eq
        cases Option.some.inj (frame.symm.trans eq)
        exact other) apart
    · rintro calls ends table found closed name ⟨z, a, d, eq, _, tag, _, _, due, owner, sends⟩
      cases Option.some.inj (frame.symm.trans eq)
      have tags : v = a := by simpa using role.symm.trans tag
      subst a
      have bound := List.contains_iff_mem.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sends).1).1
      obtain ⟨names, facts⟩ := outputs d due
      rw [names] at bound
      obtain ⟨toParent, _, _, fits⟩ := facts name bound
      have same := (Ledger.atReturn live frame flow away role member last due alive).2.1 name
      rw [ite_eq_left ⟨owner, sends⟩] at same
      unfold Ledger.now
      rw [same]
      exact fits y hy g hg (owner.trans toParent) calls ends table found closed
    · intro name writer d u input pending recipient apart z eq same
      cases Option.some.inj (frame.symm.trans eq)
      subst writer
      obtain ⟨_, _, due, mem, _⟩ := pending.facts
      obtain ⟨names, facts⟩ := outputs d due
      obtain ⟨owner, plain, safe, _⟩ := facts name mem
      have bound : name ∈ v.bound := by rw [names]; exact mem
      have present := (MemberAt.handBack_lookup direct row d.recipient name).1 bound plain
      exact (apart ⟨f, v, d, frame, away, role, member, last, due, recipient.symm.trans owner.symm,
        delivers_of_safe (f := f) (m := m) bound plain present safe⟩).elim
  · intro st g rest out events control which actual _
    have id : t.id = st.id := by injection which
    have lookup := actual.lookup
    rw [← id] at lookup
    have eq := Option.some.inj (run.lookup.symm.trans lookup)
    subst st
    have heads := List.cons.inj (run.frames.symm.trans actual.frames)
    obtain ⟨rfl, rfl⟩ := heads
    have same := run.row.symm.trans actual.row
    cases same
    subst ctl
    trivial

#print axioms returnStep

/-- An executing row can have unused copies but never a pending input. -/
theorem running (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (calls : ∀ b, f.point.caller ≠ some (.call b))
    (ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase)
    (flow : flowOf c.code.base.params c.code.base.source f.point = some w) (closed : w.closed = true)
    (name : String) :
    (L.now w.reads f.act name).target ∈ w.at_ (w.nodeAt f.point) name ∨
      UnusedAt c env m L f.act f.point w name := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have names := (listed t (List.mem_of_find?_eq_some run.lookup) f facing).2
  rcases names calls ends w flow closed name with known | ⟨_, _, _, _, pending, eq⟩ | unused
  · exact .inl known
  · exact (pending.facts.2.1.not_running past.reached frame eq.symm).elim
  · exact .inr unused

/-- A direct formation may replace an unlisted input. Through a reference,
use the actual source name's record. No sibling copy supplies that input. -/
theorem inputs (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (calls : ∀ b, f.point.caller ≠ some (.call b))
    (ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase)
    (flow : flowOf c.code.base.params c.code.base.source f.point = some w) (closed : w.closed = true)
    (present : (w.at_ (w.nodeAt f.point) r).isEmpty = false)
    (keep : (∀ value, (w.reads.stepAt w.names (w.nodeAt f.point)).forms.lookup r ≠ some value) →
      ¬UnusedAt c env m L f.act f.point w r) :
    (w.reads.stepAt w.names (w.nodeAt f.point)).Inputs
      (through? w.reads.f f.point.pos) (w.at_ (w.nodeAt f.point))
      (fun x => (L.now w.reads f.act x).target) r := by
  have names := listed.running past run calls ends flow closed
  refine ⟨present, fun unchanged => (names r).resolve_right (keep unchanged), ?_⟩
  intro t form x through
  exact (names x).resolve_right fun unused => unused.excludes.2.1 r t form through

theorem goes {next : FlowNode} (closes : w.Closes)
    (needed : (w.reads.stepAt w.names (w.nodeAt f.point)).Inputs
      (through? w.reads.f f.point.pos) (w.at_ (w.nodeAt f.point))
      (fun x => (L.now w.reads f.act x).target) r)
    (edge : next ∈ w.reads.flowEdges (w.nodeAt f.point)) :
    ((L.ordinary w f m.store).now w.reads f.act r).target ∈ w.at_ next r := by
  change ((if f.act = f.act then some (w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r)
    else L.refs f.act r).getD _).target ∈ _
  rw [ite_eq_left rfl, Option.getD_some, RefFlow.binds_target]
  exact closes.step_of_inputs needed edge

end RefersAsListed

#print axioms RefersAsListed.inputs
#print axioms RefersAsListed.goes
#print axioms Followed.listedWithoutOutputs
#print axioms InheritedReference.record
#print axioms UnusedAt.excludes
#print axioms RefersAsListed.launchInput

end Kernel

namespace Kernel

/-- The source checks for output ownership, unused names and transfer
of listed targets. These checks do not concern the run-time store. -/
structure ReferenceChecks (c : SiteCode) : Prop where
  separate : c.separateOutputs = true
  copies : c.siblingCopies = true
  transfers : c.transfers = true
  entries : c.entryCopies = true

namespace ReferenceChecks

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
  {cells : List Cell} {next : SourcePt} {j : Nat} {e : SourcePt × Launch.Args}
  {s : SourceSite} {fn : SourceFn} {member : SoloMember} {r : String}

theorem atSite {code : SiteCode} (checks : ReferenceChecks code)
    (mem : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn) :
    let reads := FnReads.of code.base.params code.base.source fn
    reads.separateOutputs s = true ∧ reads.siblingCopies code.sites s = true ∧
      (RefFlow.of reads).Closes ∧ (RefFlow.of reads).transfers s = true := by
  have sep := List.all_eq_true.mp checks.separate s mem
  have copies := List.all_eq_true.mp checks.copies s mem
  have trans := List.all_eq_true.mp checks.transfers s mem
  simp only [found, Option.any_some, Bool.and_eq_true] at sep copies trans
  exact ⟨sep, copies, RefFlow.of_closes trans.1, trans.2⟩

/-- Obtain an interval and the two table checks for the very same
entry. The activation and member index are fixed by this launch. -/
theorem startWriter (checks : ReferenceChecks c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (source : s.solo[if s.form == .run then j else 0]? = some member)
    (ready : s.form = .run → s.ready fn f.point = true)
    (writes : r ∈ (FnReads.of c.code.base.params c.code.base.source fn).outputs member) :
    let reads := FnReads.of c.code.base.params c.code.base.source fn
    let w := RefFlow.of reads
    let writer : ActId := (f.origin ++ [(m.counts f.origin).started + j], 0)
    let d : ReferenceDelivery := ⟨⟨f.origin, (m.counts f.origin).sites, j,
      env.overlap f.origin (m.counts f.origin).sites⟩, f.act, reads.outputs member⟩
    let after := L.step c.code m (.strand t.id) n
    let input := L.atLaunch c.code.base.params c.code.base.source f
    (∃ u, ReferenceDelivery.Pending c env r n after writer d u (input.refs f.act r)) ∧
      after.refs writer = input.refs f.act ∧ after.headers writer = input.headers f.act ∧
      ∃ first resume, w.memberEntry member = some first ∧ w.resume s = some resume ∧
        w.passesTo s.launchNode first r = true ∧ w.exitsTo member resume r = true := by
  obtain ⟨_, ⟨u, position⟩⟩ := ReferenceDelivery.Waiting.at_entry past run step live entry here found source writes
  obtain ⟨_, refs, headers, _⟩ := Ledger.atLaunchEntry past run step live entry here found source
  have transfer := (checks.atSite (List.mem_of_find?_eq_some here) found).2.2.2
  refine ⟨⟨u, .launch past run step live entry here found source ready writes position⟩, refs, headers, ?_⟩
  exact RefFlow.transfers.writer transfer (List.mem_of_getElem? source) (by rw [RefFlow.of_reads]; exact writes)

#print axioms startWriter

end ReferenceChecks
end Kernel

namespace Kernel

/-- Each outstanding delivery is addressed to an older activation.
This uses the actual launch, independently of the strand it ran on. -/
theorem ReferenceDelivery.Pending.distinct {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {L : Ledger} {a : ActId} {d : ReferenceDelivery} {u : StrandId} {r : String} {input : Option LastBound}
    (h : ReferenceDelivery.Pending c env r m L a d u input) : d.recipient ≠ a := by
  induction h with
  | @launch m n L t f fs store evs es cells next j e site fn member u past run step live entry here found
      source ready writes position =>
    have fresh := (Ledger.launchPosition past run step entry).1
    have alive : f.act ∈ m.store.acts := by
      apply (FrameReach.struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
      apply List.mem_append_left
      simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
      exact List.mem_cons_self
    intro eq
    apply fresh
    rw [← eq]
    exact alive
  | during _ _ _ _ _ ih => exact ih

/-- A direct formation under an allowed binding is not filtered at
return. This works for every suffix, including a captured array index. -/
theorem RefFlow.outsideRoot.formed {w : RefFlow} {first p : SPos} {pi : PosInfo}
    {x : BoundTarget} {q : TargetPlace} {name : String}
    (allowed : w.outsideRoot (.statement first p) x = true)
    (target : x.place = some q) (root : q.place.root = .binding name)
    (ok : w.reads.agreesOnOutputs (.statement first p) = true)
    (info : posInfo w.reads.f p = some pi)
    (fn : String) (inside : Option MemberAt) (starter own : ActId) (given : List String)
    (outside : homeIn inside starter name ≠ own) (path : Path) :
    let v := runMember fn w.reads.f inside starter p pi given
    let h := v.held own (.ref ⟨.binding own name, path⟩)
    ∀ place ∈ h.places, ∀ n, place.root ≠ .binding own n := by
  have home := RefFlow.outsideRoot.home allowed target root ok info fn inside starter own given
  dsimp only
  intro place mem n
  change place ∈ [(runMember fn w.reads.f inside starter p pi given).place own
    ⟨.binding own name, path⟩] at mem
  rw [List.mem_singleton.mp mem]
  simp [MemberAt.place, home, outside]

theorem MemberAt.Direct.no_redirect {reach : StrandReach} (empty : reach.redirect = [])
    (v : MemberAt) (a : ActId) (names : List String) : v.Direct a reach names := by
  intro r _
  simp [Place.redirectBy, empty]

#print axioms ReferenceDelivery.Pending.distinct
#print axioms RefFlow.outsideRoot.formed
#print axioms MemberAt.Direct.no_redirect

end Kernel

namespace Kernel.ReferenceChecks

/-- An actual run entry receives the header image of its starter.
The second case uses the same indexed launch as the copied binding,
even if a sibling has already changed the source table at this point. -/
theorem memberFrame {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
    {cells : List Cell} {next : SourcePt} {j : Nat} {e : SourcePt × Launch.Args}
    {s : SourceSite} {fn : SourceFn} {p : SPos} {pi : PosInfo}
    {inside : Option MemberAt} {given : List String}
    (checks : ReferenceChecks c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (source : s.solo[j]? = some (.statement s.first p))
    (info : posInfo fn p = some pi)
    (shape : e.1 =
      { fn := s.fn, pos := p, caller := some (.member (runMember s.fn fn inside f.act p pi given)) })
    (rooted : f.point.Rooted)
    (inputs : let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
              ∀ r, (L.now w.reads f.act r).target ∈ w.at_ s.launchNode r) :
    ListedFrame c env n (L.step c.code m (.strand t.id) n)
      (f.origin ++ [(m.counts f.origin).started + j], 0) e.1 := by
  let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
  let member := SoloMember.statement s.first p
  let v := runMember s.fn fn inside f.act p pi given
  have indexed : s.solo[if s.form == .run then j else 0]? = some member := by
    simpa only [form, beq_self_eq_true, ↓reduceIte] using source
  have mem := List.mem_of_find?_eq_some here
  have check := List.all_eq_true.mp checks.entries s mem
  rw [found, Option.any_some] at check
  change w.entryCopies c.code.sites s = true at check
  have sep := (checks.atSite mem found).1
  have agrees := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sep
    (member, j) (List.mk_mem_zipIdx_iff_getElem?.mpr source))).1
  have copies := (Ledger.atLaunchEntry past run step live entry here found indexed).2.1
  obtain ⟨same, node, _⟩ := siteNode here rooted w
  have initial : flowOf c.code.base.params c.code.base.source f.point = some w := by
    unfold flowOf
    rw [← same, found]
    rfl
  rw [shape]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z eq
    change some v = some z at eq
    rw [← Option.some.inj eq]
    rfl
  · intro range refs other eq
    cases eq
  · intro _ _ table obtainTable _ r
    have tableEq : w = table := by
      unfold flowOf at obtainTable
      dsimp only at obtainTable
      rw [found] at obtainTable
      exact Option.some.inj obtainTable
    subst table
    have start : w.memberEntry member = some (w.reads.node p 0) := rfl
    rcases RefFlow.entryCopies.classify (now := L.now w.reads f.act) check
        (List.mem_of_getElem? source) start (inputs r) with passed | ⟨pos, unused, stable⟩
    · left
      unfold Ledger.now
      rw [copies]
      simp only [Ledger.atLaunch, initial, Ledger.leave, node, ↓reduceIte, Option.getD_some]
      exact passed
    · right
      right
      have readEq : w.reads = FnReads.of c.code.base.params c.code.base.source fn :=
        RefFlow.of_reads _
      have safe := unused
      rw [readEq] at safe
      have kept : v.keeps r = false :=
        (FnReads.untouched.in_member safe agrees info s.fn inside f.act given).1
      exact ⟨member, v, _, .entry past run step live entry here found indexed,
        rfl, kept, pos, unused, stable, rfl, rfl⟩

#print axioms memberFrame

end Kernel.ReferenceChecks

namespace Kernel.ReferenceChecks

/-- At the starter's continuation, each promised name has a writer
on this launch. With no writer, the input crosses just the header. -/
theorem starterFrame {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
    {cells : List Cell} {next : SourcePt} {s : SourceSite} {fn : SourceFn}
    (checks : ReferenceChecks c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (ready : s.form = .run → s.ready fn f.point = true)
    (started : ∀ member ∈ s.solo, ∀ name ∈ (FnReads.of c.code.base.params c.code.base.source fn).outputs member,
      ∃ j e, es[j]? = some e ∧ s.solo[if s.form == .run then j else 0]? = some member)
    (rooted : f.point.Rooted) (after : next.Rooted) (sameFn : next.fn = s.fn)
    (resume : (∀ v, next.caller = some (.member v) → next.phase ≠ memberReturnPhase) →
      let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
      w.resume s = some (w.nodeAt next))
    (inputs : let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
              ∀ r, (L.now w.reads f.act r).target ∈ w.at_ s.launchNode r) :
    ListedFrame c env n (L.step c.code m (.strand t.id) n) f.act next := by
  let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
  refine ⟨after, fun _ ends table lookup _ r => ?_⟩
  have eq : w = table := by
    unfold flowOf at lookup
    rw [sameFn, found] at lookup
    exact Option.some.inj lookup
  subst table
  by_cases writer : ∃ member ∈ s.solo, r ∈ w.reads.outputs member
  · obtain ⟨member, mem, output⟩ := writer
    have readEq : w.reads = FnReads.of c.code.base.params c.code.base.source fn := RefFlow.of_reads _
    rw [readEq] at output
    obtain ⟨j, e, entry, source⟩ := started member mem r output
    obtain ⟨u, due⟩ := (checks.startWriter past run step live entry here found source ready output).1
    exact .inr (.inl ⟨_, _, u, _, due, rfl⟩)
  · left
    have transfer : w.transfers s = true := (checks.atSite (List.mem_of_find?_eq_some here) found).2.2.2
    have pass := RefFlow.transfers.unchanged (now := L.now w.reads f.act) transfer (resume ends)
      (fun a mem h => writer ⟨a, mem, h⟩) (inputs r)
    obtain ⟨same, node, _⟩ := siteNode here rooted w
    have initial : flowOf c.code.base.params c.code.base.source f.point = some w := by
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
    have crosses : L.row c.code w f m.store = L.leave w f := by
      apply Ledger.launched here
      simpa only [w, RefFlow.of_reads, FnReads.of] using ready
    simp only [Ledger.now, Ledger.step, Ledger.stepIn, Ledger.stepFrame, live, frame, initial, alive, ↓reduceIte,
      crosses, Ledger.leave, node, Option.getD_some]
    exact pass

#print axioms starterFrame

/-- Retain the entry index even when different statements construct
identical launch arguments. -/
private theorem mappedEntry {A B E : Type} {buildEntry : A → Except E B} {xs : List A}
    {ys : List B} {j : Nat} {y : B} (done : xs.mapM buildEntry = .ok ys) (atY : ys[j]? = some y) :
    ∃ x, xs[j]? = some x ∧ buildEntry x = .ok y := by
  induction xs generalizing j ys with
  | nil =>
    rw [List.mapM_nil] at done
    cases done
    simp at atY
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    cases first : buildEntry x with
    | error => rw [first] at done; cases done
    | ok b =>
      cases rest : xs.mapM buildEntry with
      | error => rw [first, rest] at done; cases done
      | ok bs =>
        rw [first, rest] at done
        cases done
        cases j with
        | zero =>
          have same : b = y := Option.some.inj atY
          subst b
          exact ⟨x, rfl, first⟩
        | succ i => exact ih rest (j := i) atY

/-- A successful run produces exactly the slots for its source list.
This also covers a member which never takes its assignment branch. -/
theorem runEntries {c : SiteCode} {s : SourceSite} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {es : Launch.Entries SourcePt}
    (form : s.form = .run)
    (made : s.positions.mapM (siteMember c.base.params c.base.source s fn pt.inside act pt.refs) = .ok es) :
    (∀ member ∈ s.solo, ∃ j : Nat, ∃ e, es[j]? = some e ∧ s.solo[j]? = some member) ∧
    (∀ (j : Nat) e, es[j]? = some e → ∃ p, s.solo[j]? = some (SoloMember.statement s.first p) ∧
      siteMember c.base.params c.base.source s fn pt.inside act pt.refs p = .ok e) := by
  have len : es.length = s.solo.length := by
    simp [mapM_ok_length made, SourceSite.solo, form]
  constructor
  · intro member mem
    obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
    have lt : j < es.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp get).1
    exact ⟨j, _, List.getElem?_eq_getElem lt, get⟩
  · intro j e entry
    obtain ⟨p, atP, created⟩ := mappedEntry made entry
    exact ⟨p, by simp [SourceSite.solo, form, atP], created⟩

#print axioms runEntries

/-- The same list of successful siteMember evaluations accounts for
both the waiting starter and every member entry in either schedule. -/
theorem runFrames {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
    {cells : List Cell} {next : SourcePt} {s : SourceSite} {fn : SourceFn}
    (checks : ReferenceChecks c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (ready : s.ready fn f.point = true)
    (made : s.positions.mapM
      (siteMember c.code.base.params c.code.base.source s fn f.point.inside f.act f.point.refs) = .ok es)
    (rooted : f.point.Rooted) (after : next.Rooted) (sameFn : next.fn = s.fn)
    (resume : (∀ v, next.caller = some (.member v) → next.phase ≠ memberReturnPhase) →
      let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
      w.resume s = some (w.nodeAt next))
    (inputs : let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
              ∀ r, (L.now w.reads f.act r).target ∈ w.at_ s.launchNode r) :
    StandingFrames.LeadsAt (ListedFrame c env n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) (.overlap es cells next) := by
  obtain ⟨started, entries⟩ := runEntries (c := c.code) (pt := f.point) form made
  constructor
  · refine checks.starterFrame past run step live here found (fun _ => ready) ?_
      rooted after sameFn resume inputs
    intro member mem _ _
    simpa only [form, beq_self_eq_true, ↓reduceIte] using started member mem
  · intro j e entry _ _ _
    obtain ⟨p, source, created⟩ := entries j e entry
    obtain ⟨pi, info, ⟨_, _, call⟩ | own⟩ := RowReasons.siteMember_entry created
    · rw [call]
      refine ⟨⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, ?_⟩
      exact fun calls => (calls f.act rfl).elim
    · refine checks.memberFrame (inside := f.point.inside) (given := f.point.refs.map (·.1))
        past run step live entry here found form source info ?_ rooted inputs
      rw [own, MemberAt.next]
      have within : p.isPrefixOf p = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
      simp only [runMember, within, ↓reduceIte]

#print axioms runFrames

end Kernel.ReferenceChecks

namespace Kernel.RefersAsListed

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

/-- A continuation changes the executing frame and possibly introduces
members. All other frames keep their inputs and outstanding writers. -/
theorem continuation (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase)
    (goes : ReferenceDelivery.Continues ctl)
    (moves : StandingFrames.LeadsAt (ListedFrame c env n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  refine listed.rowStep past (src := .strand t.id) step live ?_ ?_
  · intro active atRow y hy g hg alive other
    have frame : rowFrame? m (.strand t.id) = some f := by
      simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
    cases Option.some.inj (frame.symm.trans atRow)
    exact besideContinuation (listed y hy g hg) past run step live ends goes alive other
  · intro st g rest out events control which actual _
    have id : t.id = st.id := by injection which
    have lookup := actual.lookup
    rw [← id] at lookup
    have eq := Option.some.inj (run.lookup.symm.trans lookup)
    subst st
    obtain ⟨rfl, rfl⟩ := List.cons.inj (run.frames.symm.trans actual.frames)
    have same := run.row.symm.trans actual.row
    cases same
    exact moves

/-- Reading a run's arguments changes the caller tag but does not
execute a formation or cross a header. The starter keeps its inputs. -/
theorem preparation {s : SourceSite} {refs : List (String × Held)}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs
      (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (form : s.form = .run)
    (reads : ∀ w, flowOf c.code.base.params c.code.base.source f.point = some w →
      s.ready w.reads.f f.point = false) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have present := List.mem_of_find?_eq_some run.lookup
  have rooted := (listed t present f facing).1
  have ends : ∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase := by
    intro _ _ last
    rw [SiteCode.siteAt_run here form] at last
    cases last
  refine listed.continuation past run step live ends (.inl ⟨_, rfl⟩) ?_
  refine ⟨⟨rooted.1, fun _ _ _ eq => by cases eq⟩, ?_⟩
  intro _ _ w found closed r
  change flowOf c.code.base.params c.code.base.source f.point = some w at found
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t present
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  have kept : (L.step c.code m (.strand t.id) n).refs f.act r = L.refs f.act r := by
    simp only [Ledger.step, Ledger.stepIn, Ledger.stepFrame, live, frame, found, alive, ↓reduceIte,
      Ledger.prepared here form (reads w found)]
  have calls := (siteNode here rooted w).2.2.1
  rcases listed.running past run calls ends found closed r with ok | unused
  · left
    unfold Ledger.now
    rw [kept]
    exact ok
  · exact (unused.noRun here form).elim

#print axioms preparation
#print axioms continuation

end Kernel.RefersAsListed

namespace Kernel.ReferenceChecks

/-- A nested launch may hide the source successor at its enclosing
member's return. Otherwise the displayed point has that exact node. -/
theorem backNode {inside : Option MemberAt} {fn : String}
    (same : ∀ v, inside = some v → v.fn = fn) (p : SPos) (phase : Nat) (w : RefFlow) :
    let q := backTo inside { fn, pos := p, phase }
    q.Rooted ∧ q.fn = fn ∧
      ((∀ v, q.caller = some (.member v) → q.phase ≠ memberReturnPhase) →
        w.nodeAt q = w.reads.node p phase) := by
  cases inside with
  | none => exact ⟨⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩, rfl, fun _ => rfl⟩
  | some v =>
    have name := same v rfl
    dsimp only [backTo, MemberAt.next]
    split
    · exact ⟨⟨fun _ h => (by cases h; rfl), fun _ _ _ h => (by cases h)⟩, name, fun _ => rfl⟩
    · exact ⟨⟨fun _ h => (by cases h; rfl), fun _ _ _ h => (by cases h)⟩, name,
        fun ends => (ends v rfl rfl).elim⟩

/-- Read the continuation and the member list from the successful
launch row itself. Neither is a choice of the caller of this lemma. -/
theorem launchRun {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
    {cells : List Cell} {next : SourcePt} {s : SourceSite} {fn : SourceFn}
    (checks : ReferenceChecks c.code) (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (ready : s.ready fn f.point = true) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have rooted := (listed t (List.mem_of_find?_eq_some run.lookup) f facing).1
  obtain ⟨name, node, calls, ends⟩ := siteNode here rooted w
  have initial : flowOf c.code.base.params c.code.base.source f.point = some w := by
    unfold flowOf
    rw [← name, found]
    rfl
  have check := List.all_eq_true.mp checks.transfers s (List.mem_of_find?_eq_some here)
  rw [found, Option.any_some] at check
  have closed : w.closed = true := (Bool.and_eq_true_iff.mp check).1
  have inputs : ∀ r, (L.now w.reads f.act r).target ∈ w.at_ s.launchNode r := by
    intro r
    rw [← node]
    apply (listed.running past run calls ends initial closed r).resolve_right
    exact fun unused => unused.noRun here form
  have same : ∀ v, f.point.inside = some v → v.fn = s.fn :=
    fun v h => (rooted.1 v h).trans name.symm
  refine listed.continuation past run step live ends (.inr (.inl ⟨_, _, _, rfl⟩)) ?_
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
      have back := backNode same (stmtContinuation posInfo fn last target).1.1
        (if (stmtContinuation posInfo fn last target).1 == (last, 1) &&
          !(posInfo fn last).any (fun pi => callStatement c.code.base.params c.code.base.source pi.stmt)
        then runLeavePhase else (stmtContinuation posInfo fn last target).1.2) w
      refine checks.runFrames past run step live here found form ready made rooted back.1 back.2.1 ?_ inputs
      intro stays
      change w.resume s = some _
      rw [back.2.2 stays]
      simp [w, RefFlow.resume, RefFlow.of_reads, FnReads.of, form, final, follows]

#print axioms launchRun

end Kernel.ReferenceChecks
