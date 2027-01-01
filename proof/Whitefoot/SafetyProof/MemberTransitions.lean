module

public import Whitefoot.Arrivals
public import Whitefoot.CopyNames
public import Whitefoot.ReferenceSelection
public import Whitefoot.SiteInstances
public import Whitefoot.StateProof.Untouched
public import Whitefoot.SafetyProof.MemberCuts
public import Whitefoot.SafetyProof.MemberPoints
public import Whitefoot.SafetyProof.StarterPremise

/-! # One isolated machine transition at a member cut [PAR-1, PAR-2]

The launch row can already put the machine inside the body. Its final
symbolic edges precede the first observation. Subsequent steps may pass
from one activation to the next without changing the strand. -/

@[expose] public section

namespace Kernel.SiteEdges
open StateProof SiteSteps

/-- The state input to the launch comes from the run before it.
The statement group uses its first point. An iteration uses the
endpoint reads and the binder installed for the actual batch index. -/
inductive LaunchInput (prm : RowParams) (src : Source) (f : SourceFn) (p : SitePlace)
    (site : SourceSite) (g : Frame SourcePt) (k : Nat) (y : StrandId)
    (row : List RowEntry) (alive : String → Prop) (a : ArrivalAt (siteStateSetting src)) :
    ActiveCut src → Prop where
  | statement {here prior loops}
      (form : site.form = .run) (atIndex : site.positions[k]? = some here)
      (member : p.path[p.depth]? = some (.statement site.first here))
      (before : SiteRun (soloCode prm src f p.path) (siteJudge prm src f p.path)
        row alive g.act { fn := f.name, pos := site.first } a prior loops) :
      LaunchInput prm src f p site g k y row alive a
        ⟨(y,0), fun pt => (SoloMember.statement site.first here).holds f.name pt = true,
          ⟨{ fn := f.name, pos := here }, a, prior, []⟩⟩
  | counted {e acts st prior loops info n lower upper refs inside priorArrival out}
      (form : site.form ≠ .run) (member : p.path[p.depth]? = some (.iteration site.first))
      (bounds : g.point.caller = some (.launch (some (lower,upper)) refs inside))
      (before : SiteRun (soloCode prm src f p.path) (siteJudge prm src f p.path) row alive g.act e priorArrival prior loops)
      (look : codeAt prm src f p.path (siteJudge prm src f p.path) e = some st)
      (into : SymCode.into (soloCode prm src f p.path) { fn := f.name, pos := site.first, tag := "header" } =
        .header e acts (alone info))
      (edge : SiteSteps.SiteEdge row g.act st acts priorArrival a prior out)
      (range : CountedRange (siteJudge prm src f p.path) (siteActs st acts) a info n lower upper)
      (fresh : FreshPlacement (siteActs st acts) a (.binding (y,0) n.root)) :
      LaunchInput prm src f p site g k y row alive a
        ⟨(y,0), fun pt => (SoloMember.iteration site.first).holds f.name pt = true,
          ⟨{ fn := f.name, pos := site.first, tag := "header" }, launchedAt a y n.root (lower + k),
            FromLaunch (siteActs st acts) a out, []⟩⟩

variable {src : Source}

/-- Whenever the member's statement is visible, use the activation
of that frame, even if it runs on its parent's strand. -/
def CurrentFrame (y : StrandId) (fn : String) (u : Machine SourcePt) (x : ActiveCut src) : Prop :=
  ∀ pos, Visible u y fn pos → ∀ s g rest, u.strand? y = some s → s.frames = g :: rest → x.id = g.act

/-- The initial segment belongs to the launch. The local relation on
the machine and saved cuts must then be preserved by one equation.
It supplies no interpretation of a state. -/
def Transitions (c : Started SiteCode) (env : Env) (y : StrandId) (p : SitePlace)
    (prm : RowParams) (f : SourceFn) (D : SPt → Prop) (row : List RowEntry) (alive : String → Prop)
    (first : Machine SourcePt) (initial : ActiveCut src) : Prop :=
  let derive := siteJudge prm src f p.path
  ∃ localAt : Machine SourcePt → List (ActiveCut src) → Prop,
    (∃ x rest, CutSteps prm src f p.path derive D row alive [initial] (x :: rest) ∧
      localAt first (x :: rest) ∧ Aligned y p.fn p.offsets first x.cut) ∧
    (∀ u x rest, localAt u (x :: rest) → Aligned y p.fn p.offsets u x.cut →
      CurrentFrame y p.fn u x ∧ CutStepAt c env y p.fn p.offsets prm f p.path derive D row alive localAt u (x :: rest))

end Kernel.SiteEdges

namespace Kernel
open SiteEdges CallProof MemberEntry

/-- #2459 supplies the local simulation, including StepsSupport inside
CutSteps, from the actual indexed launch. No later machine is an input.
This statement concerns the table with no additional withdrawals. -/
def SoloMemberSteps : Prop :=
  ∀ (R : Reader) (w : Witness R) (program : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (permits : HostPermits),
    R.Accepts program → R.TrustedBase permits program env start →
    let c := R.started program start received
    ∀ (ms : Nat → Machine SourcePt) (ss : Nat → StepSource) (j : Nat) (history : Machine SourcePt → Ledger),
    Ledger.OnPrefix c env ms ss (j+1) history →
    ∀ (run : RunTo c env ms (j+1)) st g es cs q y k
      (launch : MemberLaunch c env ms (j+1) j st g es cs q y k),
    ss j = .strand st.id → BirthValues w program start received run launch →
    StarterPremise w program start received env (ms (j+1)) (ms (j+1)) y k →
    ∀ (site : SourceSite) (p : SitePlace) f, c.code.siteAt g.point = some site →
    (c.code.launchView g.point).Lists k.index p → p.withheld = {} →
    (R.source program).fn? p.fn = some f →
    ∀ row alive a initial,
    LaunchInput (R.params program) (R.source program) f p site g k.index y row alive a initial →
    a.store = siteLaunchStore c env (ms j) g history →
    a.history = ValidityDigest.ofTrace (ms j).trace →
    ∀ B : SPt → Prop, Transitions c env y p (R.params program) f
      (fun pt => B pt ∨ initial.region pt) row alive (ms (j+1)) initial

end Kernel

namespace Kernel.SiteEdges
open StateProof SiteSteps

variable {src : Source} {prm : RowParams} {f : SourceFn} {D : SPt → Prop} {row : List RowEntry}
  {alive : String → Prop} {bound : List (String × Owned)} {root : Entered src}
  {c : Started SiteCode} {env : Env} {y : StrandId} {p : SitePlace}
  {start u : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}

/-- The chosen prefix determines the active frame and the actual
binding reads. The original entry values remain available after a
change of activation. -/
theorem Transitions.visible
    (steps : Transitions c env y p prm f D row alive start ⟨(y,0), root.region, EnteredCut root⟩)
    (G : RunGround prm src f p.path (siteJudge prm src f p.path) D row alive (some root) bound)
    (path : OffsetsSeen c env y p.fn p.offsets start initial u seen L)
    {here : SPos} (visible : Visible u y p.fn here) {st : SiteState src}
    (look : codeAt prm src f p.path (siteJudge prm src f p.path) { fn := p.fn, pos := here } = some st) :
    ∃ x : ActiveCut src, ∃ v, x.Reached prm f p.path (siteJudge prm src f p.path) D row alive bound root ∧
      x.cut.point = { fn := p.fn, pos := here } ∧ CurrentFrame y p.fn u x ∧
      SitePoint row alive st x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) st v ∧
      ∀ r name (i n : Nat), p.offsets[i]? = some (.value r here) → st.formal? r = none →
        (SiteOffset.value r here).value? p.fn
          (siteStatesOf (soloCode prm src f p.path) (siteJudge prm src f p.path)) = some name →
        offsetAt y p.fn u (.value r here) = some n →
        ∃ z, contentIn (evalAll _ v st) name = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨localAt, birth, advance⟩ := steps
  obtain ⟨x, rest, all, active, aligned⟩ :=
    reached_stack G (localAt := localAt) (fun a b t h ha => (advance a b t h ha).2) birth path
  have run := all x List.mem_cons_self
  obtain ⟨pos, reads⟩ := aligned here visible
  obtain ⟨v, point, kept⟩ := run.point (s := st) (by rw [pos]; exact look)
  refine ⟨x, v, run, pos, (advance _ _ rest active aligned).1, point, kept, ?_⟩
  intro r name i n hit own named now
  exact read_under G.rules.laws point look own (reads r i n hit now) named now

#print axioms Transitions.visible

/-- The last successful direct observation can belong to an activation
that has since returned. Retain its frame and ledger, independently
of which activation now makes the access. -/
theorem Transitions.last_read {m : Machine SourcePt} {g : Frame SourcePt} {k : Nat}
    {p : SitePlace} {history launch : Ledger} (a : SoloOffset.Visit c env m g k p history)
    (steps : Transitions c env a.strand p prm f D row alive a.first
      ⟨(a.strand,0), root.region, EnteredCut root⟩)
    (G : RunGround prm src f p.path (siteJudge prm src f p.path) D row alive (some root) bound)
    {r name : String} {here : SPos} {st : SiteState src} {i n : Nat}
    (hit : p.offsets[i]? = some (.value r here))
    (value : a.observed launch i (.value r here) = some n)
    (look : codeAt prm src f p.path (siteJudge prm src f p.path) { fn := p.fn, pos := here } = some st)
    (own : st.formal? r = none)
    (named : (SiteOffset.value r here).value? p.fn
      (siteStatesOf (soloCode prm src f p.path) (siteJudge prm src f p.path)) = some name) :
    ∃ u seen L, ∃ x : ActiveCut src, ∃ v z s frame rest,
      OffsetsSeen c env a.strand p.fn p.offsets a.first (history.handoff c.code m g a.first) u seen L ∧
      offsetAt a.strand p.fn u (.value r here) = some n ∧
      OffsetsSeen.Unchanged c env a.strand p.fn (.value r here) u L a.last a.ledger ∧
      u.strand? a.strand = some s ∧ s.frames = frame :: rest ∧ x.id = frame.act ∧
      x.cut.point = { fn := p.fn, pos := here } ∧
      x.Reached prm f p.path (siteJudge prm src f p.path) D row alive bound root ∧
      SitePoint row alive st x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) st v ∧
      contentIn (evalAll _ v st) name = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨u, seen, L, path, found, suffix⟩ := a.origin hit rfl value
  have vis := visible_read found
  obtain ⟨x, v, run, pos, current, point, kept, reads⟩ := steps.visible G path vis look
  obtain ⟨z, content, number⟩ := reads r name i n hit own named found
  obtain ⟨s, frame, rest, strand, stack, _⟩ := vis
  exact ⟨u, seen, L, x, v, z, s, frame, rest, path, found, suffix, strand, stack,
    current here (visible_read found) s frame rest strand stack, pos, run, point, kept, content, number⟩

#print axioms Transitions.last_read

private theorem carry_suffix
    {fn : String} {o : SiteOffset}
    (suffix : OffsetsSeen.Unchanged c env y fn o start initial u L)
    (P : Machine SourcePt → Ledger → Prop) (atRead : P start initial)
    (advance : ∀ b w l, P b l → stepBy c env.solo b y = some w →
      OffsetsSeen.Delivered c env y b w → P w (l.step c.code b (.strand y) w)) :
    P u L := by
  induction suffix with
  | refl => exact atRead
  | step _ step _ ih => exact advance _ _ _ ih step (OffsetsSeen.delivered step)

/-- Keep an invariant of the chosen isolated execution at the very
frame that supplies the symbolic value. Each step exposes the actual
host inputs, including on the suffix after the frame has returned. -/
theorem Transitions.last_read_delivered {m : Machine SourcePt} {g : Frame SourcePt} {k : Nat}
    {p : SitePlace} {history launch : Ledger} (a : SoloOffset.Visit c env m g k p history)
    (steps : Transitions c env a.strand p prm f D row alive a.first
      ⟨(a.strand,0), root.region, EnteredCut root⟩)
    (G : RunGround prm src f p.path (siteJudge prm src f p.path) D row alive (some root) bound)
    {r name : String} {here : SPos} {st : SiteState src} {i n : Nat}
    (hit : p.offsets[i]? = some (.value r here))
    (value : a.observed launch i (.value r here) = some n)
    (look : codeAt prm src f p.path (siteJudge prm src f p.path) { fn := p.fn, pos := here } = some st)
    (own : st.formal? r = none)
    (named : (SiteOffset.value r here).value? p.fn
      (siteStatesOf (soloCode prm src f p.path) (siteJudge prm src f p.path)) = some name)
    (P : Machine SourcePt → Ledger → Prop)
    (birth : P a.first (history.handoff c.code m g a.first))
    (advance : ∀ b w l, P b l → stepBy c env.solo b a.strand = some w →
      OffsetsSeen.Delivered c env a.strand b w → P w (l.step c.code b (.strand a.strand) w)) :
    ∃ u seen L, ∃ x : ActiveCut src, ∃ v z s frame rest,
      OffsetsSeen c env a.strand p.fn p.offsets a.first (history.handoff c.code m g a.first) u seen L ∧
      P u L ∧ offsetAt a.strand p.fn u (.value r here) = some n ∧
      OffsetsSeen.Unchanged c env a.strand p.fn (.value r here) u L a.last a.ledger ∧
      P a.last a.ledger ∧ u.strand? a.strand = some s ∧ s.frames = frame :: rest ∧ x.id = frame.act ∧
      x.cut.point = { fn := p.fn, pos := here } ∧
      x.Reached prm f p.path (siteJudge prm src f p.path) D row alive bound root ∧
      SitePoint row alive st x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) st v ∧
      contentIn (evalAll _ v st) name = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨u, seen, L, x, v, z, s, frame, rest, path, found, suffix, strand, stack, active,
    pos, run, point, kept, content, number⟩ := steps.last_read a G hit value look own named
  have atRead := (path.carry P birth (fun b w l h step =>
    advance b w l h step (OffsetsSeen.delivered step))).1
  exact ⟨u, seen, L, x, v, z, s, frame, rest, path, atRead, found, suffix,
    carry_suffix suffix P atRead advance, strand, stack, active, pos, run, point, kept, content, number⟩

#print axioms Transitions.last_read_delivered
end Kernel.SiteEdges

namespace Kernel.SiteEdges
open StateProof SiteSteps

variable {src : Source} {prm : RowParams} {f : SourceFn} {row : List RowEntry}
  {alive : String → Prop} {bound : List (String × Owned)} {root : Entered src}
  {c : Started SiteCode} {env : Env} {p q : SitePlace} {m : Machine SourcePt}
  {g : Frame SourcePt} {k l : Nat} {history : Ledger}
  {a : SoloOffset.Visit c env m g k p history} {b : SoloOffset.Visit c env m g l q history}

/-- The access uses the frame actually on top. The original member
identifies the common inputs even when the active run is a child. -/
def ActiveAccess (prm : RowParams) (f : SourceFn) (a : SoloOffset.Visit c env m g k p history)
    (entry : Entered src) (B : SPt → Prop) (row : List RowEntry) (alive : String → Prop) (bound : List (String × Owned))
    (st : SiteState src) (v : SValuation) : Prop :=
  ∃ x : ActiveCut src, ∃ strand frame rest,
    a.last.strand? a.strand = some strand ∧ strand.frames = frame :: rest ∧ x.id = frame.act ∧
    x.cut.point = { fn := p.fn, pos := p.here } ∧
    x.Reached prm f p.path (siteJudge prm src f p.path) (fun pt => B pt ∨ entry.region pt) row alive bound entry ∧
    SitePoint row alive st x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some entry) st v ∧
    codeAt prm src f p.path (siteJudge prm src f p.path) p.point = some st ∧
    ∀ r name (i n : Nat), p.offsets[i]? = some (.value r p.here) → st.formal? r = none →
      (SiteOffset.value r p.here).value? p.fn
        (siteStatesOf (soloCode prm src f p.path) (siteJudge prm src f p.path)) = some name →
      offsetAt a.strand p.fn a.last (.value r p.here) = some n →
      (∀ launch, a.observed launch i (.value r p.here) = some n) ∧
      ∃ z, contentIn (evalAll _ v st) name = some (.owned (.int 64 false z)) ∧ z.toNat = n

theorem Transitions.access {B : SPt → Prop}
    (steps : Transitions c env a.strand p prm f (fun pt => B pt ∨ root.region pt) row alive a.first
      ⟨(a.strand,0), root.region, EnteredCut root⟩)
    (G : RunGround prm src f p.path (siteJudge prm src f p.path) (fun pt => B pt ∨ root.region pt) row alive (some root) bound)
    {st : SiteState src} (full : p.withheld = {})
    (look : (SoloKey.of prm src p.key f).states.get.lookup { fn := p.fn, pos := p.here } = some st) :
    ∃ v, ActiveAccess prm f a root B row alive bound st v := by
  rw [place_lookup prm src f p full] at look
  obtain ⟨x, v, run, pos, current, point, kept, reads⟩ :=
    steps.visible G a.path (visible_here a.here) look
  obtain ⟨s, frame, rest, strand, stack, _⟩ := visible_here a.here
  refine ⟨v, x, s, frame, rest, strand, stack,
    current _ (visible_here a.here) _ _ _ strand stack, pos, run, point, kept, look, ?_⟩
  intro r name i n hit own named now
  exact ⟨fun _ => a.path.current hit now, reads r name i n hit own named now⟩

/-- Compare the already chosen access valuations. No transition
premise is needed again, and the active frames need not coincide. -/
theorem ActiveAccess.paired {B C : SPt → Prop} {other : Entered src} {row' : List RowEntry}
    {alive' : String → Prop} {bound' : List (String × Owned)}
    {enter s t : SiteState src} {common v w : SValuation}
    (left : ActiveAccess prm f a root B row alive bound s v)
    (right : ActiveAccess prm f b other C row' alive' bound' t w)
    (reach : Reaches c env (Machine.start c) m)
    (wf : enter.WellFormed = true)
    (in₁ : ∀ n ∈ enter.nodes, n ∈ root.state.nodes)
    (in₂ : ∀ n ∈ enter.nodes, n ∈ other.state.nodes)
    (from₁ : KeepsInputs enter common root.value) (from₂ : KeepsInputs enter common other.value) :
    a.first = b.first ∧
    OffsetsSeen c env a.strand p.fn p.offsets a.first (history.handoff c.code m g a.first)
      a.last a.seen a.ledger ∧
    OffsetsSeen c env b.strand q.fn q.offsets a.first (history.handoff c.code m g a.first)
      b.last b.seen b.ledger ∧
    ∀ n ∈ enter.nodes, contentIn (evalAll _ v s) n.name = contentIn (evalAll _ w t) n.name := by
  have same := a.same_first reach b
  refine ⟨same, a.path, ?_, ?_⟩
  · rw [same]
    exact b.path
  obtain ⟨_, _, _, _, _, _, _, _, _, point₁, first, _⟩ := left
  obtain ⟨_, _, _, _, _, _, _, _, _, point₂, second, _⟩ := right
  obtain ⟨wf₁, sub₁, kept₁⟩ := first root rfl
  obtain ⟨wf₂, sub₂, kept₂⟩ := second other rfl
  exact members_share (m₁ := root) (m₂ := other) wf wf₁ wf₂ point₁.measured.wf.wellFormed
    point₂.measured.wf.wellFormed in₁ in₂ from₁ from₂ sub₁ sub₂ kept₁ kept₂

private theorem ActiveAccess.at_frame {B : SPt → Prop} {here : SiteState src} {v : SValuation}
    (h : ActiveAccess prm f a root B row alive bound here v) :
    ∃ x : ActiveCut src, x.cut.point = p.point ∧ CurrentFrame a.strand p.fn a.last x ∧
      x.Reached prm f p.path (siteJudge prm src f p.path) (fun pt => B pt ∨ root.region pt)
        row alive bound root ∧
      SitePoint row alive here x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) here v ∧
      codeAt prm src f p.path (siteJudge prm src f p.path) p.point = some here := by
  obtain ⟨x, s, frame, rest, strand, stack, active, pos, run, point, kept, look, _⟩ := h
  refine ⟨x, pos, ?_, run, point, kept, look⟩
  intro _ _ other g tail lookup frames
  have eq := Option.some.inj (lookup.symm.trans strand)
  subst other
  have head := (List.cons.inj (stack.symm.trans frames)).1
  exact active.trans (congrArg (fun fr : Frame SourcePt => fr.act) head)

/-- The activation on top may differ from the outer member. -/
theorem ActiveAccess.choices {B : SPt → Prop} {here : SiteState src} {v : SValuation}
    (h : ActiveAccess prm f a root B row alive bound here v) : EntryChoices root v := by
  obtain ⟨_, _, _, run, point, _⟩ := h.at_frame
  exact run.choices point

theorem ActiveAccess.named {B : SPt → Prop} {here : SiteState src} {v : SValuation}
    (h : ActiveAccess prm f a root B row alive bound here v) : NamedChoices root here v := by
  obtain ⟨x, pos, _, run, point, _, look⟩ := h.at_frame
  rw [← pos] at look
  exact run.named look point

#print axioms ActiveAccess.named
#print axioms ActiveAccess.choices

/-- Use the actual table selected by the place, including withdrawals.
Coverage, choices and row origins use one valuation at this arrival.
The run itself must follow the rewritten edges. -/
theorem place_selections (prm : RowParams) (f : SourceFn) (p : SitePlace)
    {D : SPt → Prop} {id : ActId} {loops : List (OpenLoop src)}
    {arrival : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {here : SiteState src}
    (rules : SiteRules src) (judged : D p.point)
    (look : (SoloKey.of prm src p.key f).states.get.lookup p.point = some here) :
    let code := withheldCode prm src f p.path p.withheld
    let derive := siteDerivationFor src code
    PointsFormed code derive D → RunChecks code derive →
    SiteSteps.siteAt code derive root.point = some root.state →
    SitePoint row alive root.state root.at_ root.prior root.value →
    RunFrom code derive row alive id (some root) p.point arrival prior loops →
    ∃ v, SitePoint row alive here arrival prior v ∧ SiteSteps.Begun (some root) here v ∧
      NamedChoices root here v ∧ SelectionsAt code derive p.point here arrival v := by
  intro code derive formed checks entry start run
  rw [place_states] at look
  have stated : SiteSteps.siteAt code derive p.point = some here := look
  have begun : ∀ e, some root = some e → SiteSteps.siteAt code derive e.point = some e.state ∧
      SitePoint row alive e.state e.at_ e.prior e.value := by
    intro e eq
    cases Option.some.inj eq
    exact ⟨entry, start⟩
  obtain ⟨v, point, visits⟩ := run_covered_at rules formed.listed.once checks run begun here stated
  have published := states_published rules.laws (withheld_named prm src f p.path p.withheld) formed
    (siteTable_some.mpr ⟨judged, stated⟩)
  refine ⟨v, point, visits.begun, ?_, selections_at stated published point.measured.covered⟩
  intro key used
  obtain ⟨same, present, _⟩ := MemberRun.table_names rules formed.listed.once checks begun run
    (m := root) rfl key used ⟨v, point.measured.input⟩
  rw [point.measured.covered.1, start.measured.covered.1]
  exact ⟨same, present here stated⟩

#print axioms place_selections

/-- Recover publication from the active run's formation evidence.
The access valuation is fixed before choosing any question or branch. -/
theorem ActiveAccess.selections {B : SPt → Prop} {here : SiteState src} {v : SValuation}
    (h : ActiveAccess prm f a root B row alive bound here v)
    (judged : B p.point ∨ root.region p.point) :
    ∃ x : ActiveCut src, x.cut.point = p.point ∧ CurrentFrame a.strand p.fn a.last x ∧
      x.Reached prm f p.path (siteJudge prm src f p.path) (fun pt => B pt ∨ root.region pt)
        row alive bound root ∧
      SitePoint row alive here x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) here v ∧
      SelectionsAt (soloCode prm src f p.path) (siteJudge prm src f p.path) p.point here x.cut.arrival v := by
  obtain ⟨x, pos, current, run, point, kept, look⟩ := h.at_frame
  refine ⟨x, pos, current, run, point, kept, ?_⟩
  obtain ⟨_, _, _, G, _⟩ := run
  have pub := states_published G.rules.laws (solo_named prm src f p.path) G.formed
    (siteTable_some.mpr ⟨judged, look⟩)
  exact selections_at look pub point.measured.covered

#print axioms ActiveAccess.selections

/-- Use the access valuation and history already chosen for this
visit, without selecting a second interpretation for the quotient. -/
theorem ActiveAccess.inherited {B : SPt → Prop} {entry here view : SiteState src}
    {v : SValuation} {o : Obligation} {label dividend result : String} {d j : Nat}
    (h : ActiveAccess prm f a root B row alive bound here v)
    (checked : inheritedDivision entry here view o label dividend result d j = true) :
    let given := literalInstance label dividend result d j
    literalDivision label dividend result d ∈ entry.facts ∧
    (∃ picked, rowProblem view o = some picked ∧ given ∈ picked.facts) ∧
    ∃ x : ActiveCut src, x.cut.point = p.point ∧ CurrentFrame a.strand p.fn a.last x ∧
      x.Reached prm f p.path (siteJudge prm src f p.path) (fun pt => B pt ∨ root.region pt)
        row alive bound root ∧
      SitePoint row alive here x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) here v ∧
      Holds (siteStateSetting src).toRelSetting (valueFrame here x.cut.arrival v) given.stated := by
  obtain ⟨x, pos, current, run, point, kept, _⟩ := h.at_frame
  obtain ⟨first, _, _, picked, truth⟩ := inheritedDivision_sound checked point.measured.covered
  exact ⟨first, picked, x, pos, current, run, point, kept, truth⟩

#print axioms ActiveAccess.inherited
#print axioms Transitions.access
#print axioms ActiveAccess.paired
end Kernel.SiteEdges

namespace Kernel
open SiteEdges SiteSteps MemberEntry CallProof

/-- Use the selected launch and its actual inputs to obtain the
transition family. The entry interpretation is still supplied separately
from the machine evidence, once for the chosen launch. -/
theorem SoloMemberSteps.access (steps : SoloMemberSteps)
    {R : Reader} (w : Witness R) {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {permits : HostPermits}
    (accepted : R.Accepts program) (base : R.TrustedBase permits program env start)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {j : Nat} {history : Machine SourcePt → Ledger}
    (recorded : Ledger.OnPrefix (R.started program start received) env ms ss (j+1) history)
    (run : RunTo (R.started program start received) env ms (j+1))
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {k : MemberKey} {site : SourceSite} {p : SitePlace} {f : SourceFn}
    (a : SoloOffset.Visit (R.started program start received) env (ms j) g k.index p (history (ms j)))
    (launch : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs q a.strand k)
    (chosen : ss j = .strand st.id) (first : a.first = ms (j+1))
    (inputs : LaunchInputs w program start received run launch)
    (starter : StarterPremise w program start received env (ms (j+1)) (ms (j+1)) a.strand k)
    (found : (R.started program start received).code.siteAt g.point = some site)
    (listed : ((R.started program start received).code.launchView g.point).Lists k.index p)
    (full : p.withheld = {}) (fn : (R.source program).fn? p.fn = some f)
    {row : List RowEntry} {alive : String → Prop} {bound : List (String × Owned)}
    {B : SPt → Prop} {root : Entered (R.source program)} {before : ArrivalAt (siteStateSetting (R.source program))}
    (entry : LaunchInput (R.params program) (R.source program) f p site g k.index a.strand row alive before
      ⟨(a.strand,0), root.region, EnteredCut root⟩)
    (store : before.store = siteLaunchStore (R.started program start received) env (ms j) g history)
    (trace : before.history = ValidityDigest.ofTrace (ms j).trace)
    (G : RunGround (R.params program) (R.source program) f p.path
      (siteJudge (R.params program) (R.source program) f p.path) (fun pt => B pt ∨ root.region pt) row alive (some root) bound)
    {s : SiteState (R.source program)}
    (look : (SoloKey.of (R.params program) (R.source program) p.key f).states.get.lookup
      { fn := p.fn, pos := p.here } = some s) :
    ∃ v, ActiveAccess (R.params program) f a root B row alive bound s v := by
  have birth := MemberEntry.launchValues w accepted base run launch inputs
  have localSteps := steps R w program start received env permits accepted base ms ss j history recorded
    run st g es cs q a.strand k launch chosen birth starter site p f found listed full fn
    row alive before _ entry store trace B
  rw [← first] at localSteps
  exact Transitions.access (a := a) (B := B) localSteps G full look

#print axioms SoloMemberSteps.access
end Kernel

namespace Kernel.SiteEdges
open StateProof SiteSteps MemberEntry CallProof
open DescribeProof.AtomicPoints (Flat)

/-- Outside members and atomic openings, the actual arrival already
uses the launch store. Neither equality depends on the chosen ledger. -/
theorem launch_snapshot {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {src : Source} (history : Machine SourcePt → Ledger)
    (records : Option (ArrivalState SourcePt)) (strand : StrandId)
    (outside : g.point.inside = none) (plain : inAtomicBody c.code.base.source g.point = false) :
    let a := arrivalRead (siteStateSetting src) ValidityDigest.ofTrace referentBinding records strand g m
    a.store = siteLaunchStore c env m g history ∧ a.history = ValidityDigest.ofTrace m.trace := by
  have names : swapOwner g.act (homeIn g.point.inside g.act) = id := by
    funext r
    cases r <;> simp [swapOwner, homeIn, outside] <;> split <;> simp_all
  refine ⟨?_, rfl⟩
  change m.store = siteStore _ _ m g
  simp only [siteStore, plain, Bool.false_eq_true, ↓reduceIte, launchStore, names, Store.renamed_id]

/-- Read a physical place in the launch namespace. This also covers
absent values, subobjects and the selectors of stored references. -/
theorem launch_place {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger) (p : Place)
    (plain : openingKey g.act (ReferenceSelection.names g p.root) = false) :
    (siteLaunchStore c env m g history).get? (p.renamed (ReferenceSelection.names g)) =
      (m.store.get? p).map (Held.renamed (ReferenceSelection.names g)) := by
  rw [← Store.get?_renamed (ReferenceSelection.names_inj g)]
  unfold siteLaunchStore Store.get?
  rw [siteStore_ordinary _ _ _ _ (p.renamed (ReferenceSelection.names g)).root plain]
  rfl

/-- Transport the store part of STATE-1 for a nonformal root. The
physical read must agree with the earlier read, including any
redirection. Only a retained entry version needs an entry comparison. -/
theorem launch_agreement {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {src : Source} {s : SiteState src} {memo : List (String × Option Held)}
    {entry before : Store} {r ver : String} {old p : Place}
    (ordinary : s.formal? r = none)
    (agree : RootAgreement s memo entry before r ver old)
    (plain : openingKey g.act (ReferenceSelection.names g p.root) = false)
    (same : m.store.get? p = before.get? old)
    (stable : ∀ h, before.get? old = some h → h.renamed (ReferenceSelection.names g) = h)
    (saved : s.has (entryVerName r) = true →
      entry.get? (p.renamed (ReferenceSelection.names g)) = entry.get? old) :
    RootAgreement s memo entry (siteLaunchStore c env m g history) r ver
      (p.renamed (ReferenceSelection.names g)) := by
  have now : (siteLaunchStore c env m g history).get? (p.renamed (ReferenceSelection.names g)) =
      before.get? old := by
    rw [launch_place history p plain, same]
    cases eq : before.get? old with
    | none => rfl
    | some h => exact congrArg some (stable h eq)
  simp only [RootAgreement, ordinary] at agree ⊢
  rw [now]
  refine ⟨agree.1, agree.2.1, fun kept => ?_⟩
  rw [saved kept]
  exact agree.2.2 kept

#print axioms launch_place
#print axioms launch_agreement

/-- Changing any finite set of placements unused by the node
definitions keeps the entire evaluation, including absent contents. -/
theorem launch_eval {src : Source} (s : SiteState src) (v : SValuation)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = v.place r)
    (free : ∀ n ∈ s.nodes, ∀ r ∈ changed, r ∉ n.placeRoots) :
    evalAll _ { v with place := place } s = evalAll _ v s := by
  induction changed generalizing place with
  | nil =>
    have eq : place = v.place := funext fun r => away r (by simp)
    subst place
    rfl
  | cons x xs ih =>
    let rest := fun r => if r = x then v.place r else place r
    have prev := ih rest (by
      intro r off
      by_cases h : r = x
      · simp [rest, h]
      · unfold rest
        rw [ite_eq_right h]
        exact away r (by simp [h, off]))
      (fun n hn r hr => free n hn r (List.mem_cons_of_mem _ hr))
    exact (evalAll_place_fresh { v with place := rest } place (root := x)
      (fun r ne => by simp [rest, ne]) s (fun n hn => free n hn x (by simp))).trans prev

/-- Each selected place is read at its physical owner. Renaming
reference selectors cannot change the owned projection. -/
theorem launch_owned {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger) (q : Place)
    (plain : openingKey g.act q.root = false) :
    ownedAt (siteLaunchStore c env m g history) q =
      ownedAt m.store (q.renamed (ReferenceSelection.names g)) := by
  let p := q.renamed (ReferenceSelection.names g)
  have back : p.renamed (ReferenceSelection.names g) = q := by
    simp only [p, Place.renamed, ReferenceSelection.names, swapOwner_twice]
  have ok : openingKey g.act (ReferenceSelection.names g p.root) = false := by
    change openingKey g.act (p.renamed (ReferenceSelection.names g)).root = false
    rwa [back]
  have read := launch_place (c := c) (env := env) (m := m) (g := g) history p ok
  rw [back] at read
  change ownedAt _ q = ownedAt m.store p
  unfold ownedAt
  rw [read]
  cases m.store.get? p with
  | none => rfl
  | some h => cases h <;> rfl

/-- The empty range makes no element demand. In a nonempty range
the order and multiplicity are those of the original capture. -/
theorem launch_capture {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger) {before : Store} (h : Held)
    (physical : ∀ q ∈ heldPlaces h, openingKey g.act q.root = false ∧
      ownedAt m.store (q.renamed (ReferenceSelection.names g)) = ownedAt before q) :
    captureContents (siteLaunchStore c env m g history) h = captureContents before h := by
  have same : ∀ q ∈ heldPlaces h, ownedAt (siteLaunchStore c env m g history) q = ownedAt before q := by
    intro q mem
    obtain ⟨plain, eq⟩ := physical q mem
    exact (launch_owned (c := c) (env := env) (m := m) (g := g) history q plain).trans eq
  cases h with
  | owned _ => rfl
  | ref p _ => exact same p (List.mem_singleton.mpr rfl)
  | range b es ks =>
    have slots : es.map (ownedAt (siteLaunchStore c env m g history)) = es.map (ownedAt before) :=
      List.map_congr_left same
    simp only [captureContents, projectRange, projectSlots, slots]

#print axioms launch_owned
#print axioms launch_capture

/-- Ordinary roots move with the launch namespace. Formal roots
keep their locations and compare only the selected owned values. -/
structure LaunchReads {src : Source} (s : SiteState src) (a : ArrivalAt (siteStateSetting src))
    (v : SValuation) (m : Machine SourcePt) (g : Frame SourcePt) (place : String → Option Place) : Prop where
  ordinary : ∀ rv ∈ s.roots, ∀ old, a.place rv.1 = some old →
      s.formal? rv.1 = none → ∃ p : Place,
        place rv.1 = some (p.renamed (ReferenceSelection.names g)) ∧
        openingKey g.act (ReferenceSelection.names g p.root) = false ∧
        m.store.get? p = a.store.get? old ∧
        (∀ h, a.store.get? old = some h → h.renamed (ReferenceSelection.names g) = h) ∧
        (s.has (entryVerName rv.1) = true →
          a.entry.get? (p.renamed (ReferenceSelection.names g)) = a.entry.get? old)
  formal : ∀ rv ∈ s.roots, ∀ d, s.formal? rv.1 = some d → ∀ old, a.place rv.1 = some old →
    place rv.1 = some old ∧ ∀ h, contentIn (evalAll _ v s) d.capture = some h →
      ∀ q ∈ heldPlaces h, openingKey g.act q.root = false ∧
        ownedAt m.store (q.renamed (ReferenceSelection.names g)) = ownedAt a.store q

/-- Reinterpret an arrival with ordinary and formal roots at launch. Each
physical place is compared separately with the earlier read. Entry
values keep their original store and branch choices are unchanged. -/
theorem launch_coverage_of_reads {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {src : Source} {s : SiteState src} {v : SValuation} {a : ArrivalAt (siteStateSetting src)}
    (wf : s.WellFormed = true) (covered : CoversUnder _ s a v)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = a.place r)
    (free : ∀ n ∈ s.nodes, ∀ r ∈ changed, r ∉ n.placeRoots)
    (roots : LaunchReads s a v m g place) :
    let w := { v with place := place }
    CoversUnder _ s { a with
      place := place
      store := siteLaunchStore c env m g history
      history := ValidityDigest.ofTrace m.trace } w ∧ KeepsInputs s v w := by
  obtain ⟨took, placed, choices, reads, facts⟩ := covered
  have same := launch_eval s v place changed
    (fun r h => (away r h).trans (congrFun placed.symm r)) free
  have kept : KeepsInputs s v { v with place := place } := fun n _ => by rw [same]
  refine ⟨⟨took, rfl, choices, ?_, ?_⟩, kept⟩
  · intro rv mem
    obtain ⟨old, loc, agree⟩ := reads rv mem
    rw [same]
    cases formal : s.formal? rv.1 with
    | none =>
      obtain ⟨p, atLaunch, plain, physical, stable, saved⟩ := roots.ordinary rv mem old loc formal
      exact ⟨_, atLaunch, launch_agreement history formal agree plain physical stable saved⟩
    | some d =>
      obtain ⟨atLaunch, unchanged⟩ := roots.formal rv mem d formal old loc
      refine ⟨old, atLaunch, ?_⟩
      simp only [RootAgreement, formal] at agree ⊢
      rw [formalAgreement_agree s d (evalAll _ v s) a.entry (siteLaunchStore c env m g history)
        a.store rv.1 rv.2 old (fun h cap =>
        launch_capture (c := c) (env := env) (m := m) (g := g) history h (unchanged h cap))]
      exact agree
  · exact factsHold_of_agreement wf kept (fun _ _ h => h) (fun _ _ _ _ => rfl)
      (fun x _ _ is => absurd (is.symm.trans (no_constants (src := src) x)) (Option.some_ne_none _)) facts

/-- Reinterpret an arrival with ordinary roots at launch. Each
physical place is compared separately with the earlier read. Entry
values keep their original store and branch choices are unchanged. -/
theorem launch_coverage {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {src : Source} {s : SiteState src} {v : SValuation} {a : ArrivalAt (siteStateSetting src)}
    (wf : s.WellFormed = true) (covered : CoversUnder _ s a v)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = a.place r)
    (free : ∀ n ∈ s.nodes, ∀ r ∈ changed, r ∉ n.placeRoots)
    (roots : ∀ rv ∈ s.roots, ∀ old, a.place rv.1 = some old →
      s.formal? rv.1 = none ∧ ∃ p : Place,
        place rv.1 = some (p.renamed (ReferenceSelection.names g)) ∧
        openingKey g.act (ReferenceSelection.names g p.root) = false ∧
        m.store.get? p = a.store.get? old ∧
        (∀ h, a.store.get? old = some h → h.renamed (ReferenceSelection.names g) = h) ∧
        (s.has (entryVerName rv.1) = true →
          a.entry.get? (p.renamed (ReferenceSelection.names g)) = a.entry.get? old)) :
    let w := { v with place := place }
    CoversUnder _ s { a with
      place := place
      store := siteLaunchStore c env m g history
      history := ValidityDigest.ofTrace m.trace } w ∧ KeepsInputs s v w := by
  apply launch_coverage_of_reads (c := c) (env := env) (m := m) (g := g) history wf covered place changed away free
  constructor
  · exact fun rv mem old loc _ => (roots rv mem old loc).2
  · intro rv mem d formal old loc
    exact absurd (formal.symm.trans (roots rv mem old loc).1) (Option.some_ne_none _)

/-- Carry the original measures, row types and captured versions to
one common launch valuation before installing any private binders. -/
theorem launch_point {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {src : Source} {s : SiteState src} {v : SValuation} {a : ArrivalAt (siteStateSetting src)}
    {row : List RowEntry} {alive : String → Prop} {prior : SValuation → Prop}
    (point : SitePoint row alive s a prior v)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = a.place r)
    (free : ∀ n ∈ s.nodes, ∀ r ∈ changed, r ∉ n.placeRoots)
    (roots : LaunchReads s a v m g place) :
    let w := { v with place := place }
    SitePoint row alive s { a with
      place := place
      store := siteLaunchStore c env m g history
      history := ValidityDigest.ofTrace m.trace } (FromLaunch s a prior) w ∧ KeepsInputs s v w := by
  have wf := point.measured.wf
  have hw := wf.wellFormed
  have cov := point.measured.covered
  obtain ⟨cover, keep⟩ := launch_coverage_of_reads (c := c) (env := env) history hw cov place changed away free roots
  have sub : ∀ n ∈ s.nodes, n ∈ s.nodes := fun _ h => h
  refine ⟨⟨?_, point.typed.took rfl, ?_⟩, keep⟩
  · refine point.measured.advance wf sub rfl keep rfl ?_
      ⟨v, point.measured.input, cov, keep⟩ cover ?_
    · exact fun x _ _ is => absurd (is.symm.trans (no_constants (src := src) x)) (Option.some_ne_none _)
    · intro p hp
      exact point.measured.typed.inherited wf wf sub keep hp
  · have values : ReferentVersions.AtFormals s v
        (ReferentVersions.ValueAt _ row alive (siteLaunchStore c env m g history)) := by
      intro r d formal
      obtain ⟨ver, ty, h, root, type, cap, was⟩ := point.values r d formal
      obtain ⟨old, loc, _⟩ := cov.2.2.2.1 (r, ver) (mem_of_lookup _ root)
      have unchanged := (roots.formal (r, ver) (mem_of_lookup _ root) d formal old loc).2
      exact ⟨ver, ty, h, root, type, cap,
        was.kept (launch_capture (m := m) (g := g) history h (unchanged h cap))⟩
    exact values.surviving hw hw sub (fun _ _ h => ⟨h, rfl⟩) keep

#print axioms launch_eval
#print axioms launch_coverage_of_reads
#print axioms launch_coverage
#print axioms launch_point

/-- A named endpoint is an ordinary root. The two arrivals may
locate it differently, but both read the retained version. -/
theorem kept_endpoint {σ : StateSetting} {s : State σ} {a b : ArrivalAt σ} {v w : SValuation}
    (first : CoversUnder σ s a v) (second : CoversUnder σ s b w) (keep : KeepsInputs s v w)
    {x r ver : String} {ty : σ.Ty} {p : Place} (named : s.names.lookup x = some r)
    (root : s.rootVer r = some ver) (typed : s.tyOf ver = some ty) (loc : a.place r = some p) :
    ∃ q, b.place r = some q ∧ b.store.get? q = a.store.get? p := by
  have mem : (r, ver) ∈ s.roots := mem_of_lookup _ root
  obtain ⟨u, atU, left⟩ := first.2.2.2.1 _ mem
  obtain ⟨q, atQ, right⟩ := second.2.2.2.1 _ mem
  obtain rfl := Option.some.inj (loc.symm.trans atU)
  dsimp only at left right
  simp only [RootAgreement, formal?_of_name named] at left right
  obtain ⟨n, hn, eq⟩ := node_of_has (has_of_tyOf typed)
  have same := keep n hn
  rw [eq] at same
  exact ⟨q, atQ, right.1.trans (same.symm.trans left.1.symm)⟩

/-- The private header still reads the same interval after moving
the launch bindings. Neither endpoint needs a second machine read. -/
theorem kept_range {src : Source} {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)}
    {v w : SValuation} {derive : SiteState src → Obligation → Bool} {info : HeaderInfo}
    {n : Counted} {lo hi : Int} (rules : SiteRules src)
    (first : CoversUnder _ s a v) (second : CoversUnder _ s b w) (keep : KeepsInputs s v w)
    (range : CountedRange derive s a info n lo hi) : CountedRange derive s b info n lo hi := by
  obtain ⟨formed, counter, ⟨rl, ru, pl, pu, nl, nu, ty, lp, up, low, high⟩, absent, free⟩ := range
  have hc : (alone info).counted = some n := counter
  obtain ⟨_, _, _, _, _, ends⟩ := HeaderBinder.countedOk_of rules.laws formed hc
  obtain rfl := Option.some.inj (nl.symm.trans ends.nameLower)
  obtain rfl := Option.some.inj (nu.symm.trans ends.nameUpper)
  obtain ⟨l, left, lower⟩ := kept_endpoint first second keep nl ends.verLower ends.tyLower lp
  obtain ⟨u, right, upper⟩ := kept_endpoint first second keep nu ends.verUpper ends.tyUpper up
  exact ⟨formed, counter, ⟨_, _, l, u, nl, nu, ty, left, right, lower.trans low, upper.trans high⟩,
    absent, free⟩

/-- Choose the launch valuation once. Every installed index keeps
the original inputs, including those computed before renaming. -/
theorem launch_batch {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {src : Source} {s : SiteState src} {v : SValuation} {a : ArrivalAt (siteStateSetting src)}
    {row : List RowEntry} {alive : String → Prop} {prior : SValuation → Prop}
    {derive : SiteState src → Obligation → Bool} {info : HeaderInfo} {n : Counted} {lo hi : Int}
    (rules : SiteRules src) (point : SitePoint row alive s a prior v)
    (range : CountedRange derive s a info n lo hi)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = a.place r)
    (free : ∀ node ∈ s.nodes, ∀ r ∈ changed, r ∉ node.placeRoots)
    (roots : LaunchReads s a v m g place) :
    let w := { v with place := place }
    let b := { a with
      place := place
      store := siteLaunchStore c env m g history
      history := ValidityDigest.ofTrace m.trace }
    SitePoint row alive s b (FromLaunch s a prior) w ∧ KeepsInputs s v w ∧
      CountedRange derive s b info n lo hi ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement s b (.binding (y,0) n.root) →
        lo ≤ z → z < hi → 0 ≤ z → z < 2^64 →
        let u := launchedValue w b y n z
        SitePoint row alive (header _ derive s (alone info)).readMeasures (launchedAt b y n.root z)
          (FromLaunch s b (FromLaunch s a prior)) u ∧ KeepsInputs s v u ∧
          ∀ node ∈ s.nodes, node ∈ (header _ derive s (alone info)).readMeasures.nodes := by
  obtain ⟨common, kept⟩ := launch_point (c := c) (env := env) history point place changed away free roots
  have moved := kept_range rules point.measured.covered common.measured.covered kept range
  refine ⟨common, kept, moved, ?_⟩
  intro y z fresh low high zero limit
  obtain ⟨child, next, nodes⟩ := common.launched_value rules moved fresh low high zero limit
  exact ⟨child, fun node mem => (kept node mem).trans (next node mem), nodes⟩

#print axioms kept_endpoint
#print axioms kept_range
#print axioms launch_batch

/-- A source binder ends in its position, even for a hidden endpoint.
It cannot be replaced by an opened state in the launch ledger. -/
private theorem binder_ordinary (act : ActId) (x : String) (pos : SPos) :
    openingKey act (.binding act (binderName x pos)) = false := by
  obtain ⟨u, closed⟩ := position_closed pos
  have last : (binderName x pos).toList.getLast? = some ']' := by
    rw [binderName, String.toList_append, closed, ← List.append_assoc, List.getLast?_concat]
  simp only [openingKey, namesOpened, last, show (some ']' == some '^') = false by decide,
    Bool.and_false, Bool.false_and]

/-- Read the binding under the launching frame's name. Its machine
owner can be an ancestor. No equality of whole stores is required. -/
theorem launch_binder {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {x : String} {pos : SPos} {value : Owned}
    (read : m.store.get? (Place.binding (homeIn g.point.inside g.act (binderName x pos)) (binderName x pos)) =
      some (.owned value)) :
    (siteLaunchStore c env m g history).get? (Place.binding g.act (binderName x pos)) = some (.owned value) := by
  change (siteLaunchStore c env m g history).root? (.binding g.act (binderName x pos)) = _
  unfold siteLaunchStore
  rw [siteStore_ordinary _ _ _ _ _ (binder_ordinary g.act x pos)]
  exact ReferenceSelection.launchLookup (r := binderName x pos) (f := g) (m := m) (h := .owned value) read

/-- Transfer just the two endpoint reads of a counted launch.
The comparison is with the binding before redirection at launch,
even if the earlier strand had its own redirection table. -/
theorem launch_endpoint {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger)
    {src : Source} {b : ArrivalAt (siteStateSetting src)} {parent : Strand SourcePt}
    {lo hi : Int} {refs inside} {stmt : Tree} {pos : SPos}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    (locate : ∀ r ∈ [loopBinder stmt pos, hiddenName "upper" pos],
      b.place r = some (parent.reached (Place.binding (homeIn inside g.act r) r)))
    (same : ∀ r ∈ [loopBinder stmt pos, hiddenName "upper" pos],
      let p := Place.binding (homeIn inside g.act r) r
      b.store.get? (parent.reached p) = m.store.get? p) :
    ∀ r ∈ [loopBinder stmt pos, hiddenName "upper" pos], ∀ p z,
      b.place r = some p → b.store.get? p = some (.owned (.int 64 false z)) →
      (siteLaunchStore c env m g history).get? (Place.binding g.act r) = some (.owned (.int 64 false z)) := by
  intro r mem p z place read
  have eq := Option.some.inj (place.symm.trans (locate r mem))
  rw [eq, same r mem] at read
  have owner : g.point.inside = inside := by simp [SourcePt.inside, caller]
  rw [← owner] at read
  rcases List.mem_cons.mp mem with rfl | last
  · exact launch_binder (g := g) (x := (bindsIn stmt 0).headD "") (pos := pos ++ [0]) history read
  · obtain rfl := List.mem_singleton.mp last
    exact launch_binder (g := g) (x := "#" ++ "upper") (pos := pos) history read

#print axioms launch_binder
#print axioms launch_endpoint

/-- Formation includes the predecessors before the member. Restricting
the domain to the body would lose the incoming edge of the header. -/
theorem RunGround.before {src : Source} {prm : RowParams} {f : SourceFn} {p : SitePlace}
    {B : SPt → Prop} {member : SoloMember} {bound : List (String × Owned)}
    (row : List RowEntry) (alive : String → Prop)
    (reads : SiteReads src prm bound) (rules : SiteRules src) (found : src.fn? p.fn = some f)
    (flat : Flat f.body)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (runs : Runs p.path) (ok : member.owesNothing prm src f (soloCode prm src f p.path) = true)
    (launch : LaunchFormed prm src f p.path member B)
    (checks : RunChecks (soloCode prm src f p.path) (siteJudge prm src f p.path)) :
    RunGround prm src f p.path (siteJudge prm src f p.path)
      (fun pt => B pt ∨ member.holds f.name pt = true) row alive none bound :=
  ⟨reads, rules, List.mem_of_find?_eq_some found, flat, starts, runs, member_points ok launch, checks, nofun⟩

/-- When every questioning point belongs to the launch prefix or
the body, ordinary invariants and internal back edges require no
external soundness evidence. Only back edges crossing that boundary
or running outside the body need separate formation. -/
theorem RunGround.before_plain {src : Source} {prm : RowParams} {f : SourceFn} {p : SitePlace}
    {B : SPt → Prop} {member : SoloMember} {bound : List (String × Owned)}
    (row : List RowEntry) (alive : String → Prop)
    (reads : SiteReads src prm bound) (rules : SiteRules src) (found : src.fn? p.fn = some f)
    (flat : Flat f.body)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (runs : Runs p.path) (ok : member.owesNothing prm src f (soloCode prm src f p.path) = true)
    (launch : LaunchFormed prm src f p.path member B)
    (local_ : ∀ e q acts inv site, q ∈ (soloCode prm src f p.path).order →
      SymCode.into (soloCode prm src f p.path) q = .invariant e acts inv site →
      (B q ∨ member.holds f.name q = true) ∧ inv.certificate = none)
    (headers : ∀ e q acts info, q ∈ (soloCode prm src f p.path).order →
      SymCode.into (soloCode prm src f p.path) q = .header e acts info →
      (B q ∨ member.holds f.name q = true) ∧
      ∀ x ∈ SymCode.nextInputs (soloCode prm src f p.path) q, ∀ s,
        codeAt prm src f p.path (siteJudge prm src f p.path) x.1 = some s →
        ¬ (member.holds f.name x.1 = true ∧ member.holds f.name q = true) →
        (B x.1 ∨ member.holds f.name x.1 = true) ∧ EdgeFormed s x.2) :
    RunGround prm src f p.path (siteJudge prm src f p.path)
      (fun pt => B pt ∨ member.holds f.name pt = true) row alive none bound := by
  refine RunGround.before row alive reads rules found flat starts runs ok launch
    (plain_run_checks rules (solo_named prm src f p.path) (member_points ok launch) local_ ?_)
  intro e q acts info listed edge
  obtain ⟨domain, outside⟩ := headers e q acts info listed edge
  refine ⟨domain, ?_⟩
  rintro ⟨r, back⟩ mem s look
  by_cases both : member.holds f.name r = true ∧ member.holds f.name q = true
  · exact ⟨.inr both.1, (judged_edge ok both.1 both.2 listed (List.mem_append_right _ mem) look).edge⟩
  · exact outside (r, back) mem s look both

#print axioms RunGround.before_plain

/-- Choose the interpretation before selecting either child. The same
valuation covers the post-endpoint state for all indices. -/
theorem RunGround.entering {src : Source} {prm : RowParams} {f : SourceFn}
    {path : List SoloMember} {D : SPt → Prop} {bound : List (String × Owned)}
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {e : SPt}
    {acts : List (Act (siteStateSetting src))} {s : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop}
    {loops : List (OpenLoop src)}
    (G : RunGround prm src f path (siteJudge prm src f path) D row alive none bound)
    (before : SiteRun (soloCode prm src f path) (siteJudge prm src f path) row alive id e a prior loops)
    (look : codeAt prm src f path (siteJudge prm src f path) e = some s)
    (edge : SiteSteps.SiteEdge row id s acts a b prior out) :
    ∃ u v, SitePoint row alive s a prior u ∧ SitePoint row alive (siteActs s acts) b out v ∧
      KeepsInputs s u v ∧ ∀ n ∈ s.nodes, n ∈ (siteActs s acts).nodes := by
  obtain ⟨u, point, _⟩ := run_covered_at G.rules G.formed.listed.once G.checks before G.begun s look
  obtain ⟨v, next, kept, nodes⟩ := point.acts G.rules edge
  exact ⟨u, v, point, next, kept, nodes⟩

/-- The indexed birth supplies both bounds and the installed integer.
Use the same post-endpoint arrival for the launch input and the
private header. No member run or interpreted child is an input. -/
theorem counted_ground_value {R : Reader} {w : Witness R} {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {ms : Nat → Machine SourcePt} {j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {next : SourcePt}
    {y : StrandId} {k : MemberKey} {site : SourceSite} {p : SitePlace} {f : SourceFn}
    {run : RunTo (R.started program start received) env ms (j+1)}
    {launch : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs next y k}
    (birth : BirthValues w program start received run launch)
    (found : (R.code program).siteAt g.point = some site) (loop : site.form ≠ .run)
    (member : p.path[p.depth]? = some (.iteration site.first))
    {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)} {e : SPt} {acts : List (Act (siteStateSetting (R.source program)))}
    {info : HeaderInfo} {n : Counted} {s head : SiteState (R.source program)}
    {a b : ArrivalAt (siteStateSetting (R.source program))} {prior out : SValuation → Prop} {loops : List (OpenLoop (R.source program))}
    (G : RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      (fun pt => B pt ∨ (SoloMember.iteration site.first).holds f.name pt = true) row alive none bound)
    (before : SiteRun (soloCode (R.params program) (R.source program) f p.path) (siteJudge (R.params program) (R.source program) f p.path) row alive g.act e a prior loops)
    (look : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path) e = some s)
    (into : SymCode.into (soloCode (R.params program) (R.source program) f p.path) { fn := f.name, pos := site.first, tag := "header" } =
      .header e acts (alone info))
    (stated : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      { fn := f.name, pos := site.first, tag := "header" } = some head)
    (edge : SiteSteps.SiteEdge row g.act s acts a b prior out)
    {v : SValuation} (common : SitePoint row alive (siteActs s acts) b out v)
    (function : (R.code program).base.source.fn? site.fn = some f)
    (binder : ∀ pi, posInfo f site.first = some pi → n.root = loopBinder pi.stmt site.first)
    (range : ∀ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) →
      CountedRange (siteJudge (R.params program) (R.source program) f p.path) (siteActs s acts) b info n lo hi)
    (fresh : FreshPlacement (siteActs s acts) b (.binding (y,0) n.root)) :
    ∃ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
    ∃ root : Entered (R.source program), root.state = head ∧
      root.value = launchedValue v b y n (lo + k.index) ∧
      LaunchInput (R.params program) (R.source program) f p site g k.index y row alive b ⟨(y,0), root.region, EnteredCut root⟩ ∧
      RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
        (fun pt => B pt ∨ root.region pt) row alive (some root) bound ∧
      KeepsInputs (siteActs s acts) v root.value ∧
      (∀ node ∈ (siteActs s acts).nodes, node ∈ root.state.nodes) ∧
      root.at_.history = b.history ∧
      root.at_.store.root? (.binding (y,0) n.root) = (ms (j+1)).store.root? (.binding (y,0) n.root) := by
  obtain ⟨fn, pi, lo, hi, refs, inside, fnAt, pos, caller, installed, low, high, zero, limit⟩ :=
    birth.iteration site found loop
  rw [Option.some.inj (fnAt.symm.trans function)] at pos
  rw [← binder pi pos] at installed
  have ends := range lo hi refs inside caller
  obtain rfl := made_at G.formed.listed.once stated into
    (raw := header _ (siteJudge (R.params program) (R.source program) f p.path) (siteActs s acts) (alone info)) (by
      change ((codeAt (R.params program) (R.source program) f p.path
        (siteJudge (R.params program) (R.source program) f p.path) e).map (fun st => siteActs st acts)).map _ = _
      rw [look]
      rfl)
  let value := launchedValue v b y n (lo + k.index)
  obtain ⟨point, keeps, nodes⟩ := common.launched_value G.rules ends fresh low high zero limit
  let root : Entered (R.source program) := ⟨{ fn := f.name, pos := site.first, tag := "header" },
    (header _ (siteJudge (R.params program) (R.source program) f p.path) (siteActs s acts) (alone info)).readMeasures,
    launchedAt b y n.root (lo + k.index), FromLaunch (siteActs s acts) b out, value,
    fun pt => (SoloMember.iteration site.first).holds f.name pt = true⟩
  refine ⟨lo, hi, refs, inside, caller, root, rfl, rfl, .counted (k := k.index) loop member caller before look into edge ends fresh,
    ⟨G.reads, G.rules, G.listed, G.flat, G.starts, G.runs, G.formed, G.checks, ?_⟩,
    keeps, nodes, rfl, ?_⟩
  · intro other eq
    cases Option.some.inj eq
    exact ⟨stated, point⟩
  · rw [installed]
    simp [root, launchedAt, Store.root?, Store.setRoot]

/-- The birth and storage projection for clients that do not compare the private headers. -/
theorem counted_ground {R : Reader} {w : Witness R} {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {ms : Nat → Machine SourcePt} {j : Nat}
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {next : SourcePt}
    {y : StrandId} {k : MemberKey} {site : SourceSite} {p : SitePlace} {f : SourceFn}
    {run : RunTo (R.started program start received) env ms (j+1)}
    {launch : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs next y k}
    (birth : BirthValues w program start received run launch)
    (found : (R.code program).siteAt g.point = some site) (loop : site.form ≠ .run)
    (member : p.path[p.depth]? = some (.iteration site.first))
    {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)} {e : SPt} {acts : List (Act (siteStateSetting (R.source program)))}
    {info : HeaderInfo} {n : Counted} {s head : SiteState (R.source program)}
    {a b : ArrivalAt (siteStateSetting (R.source program))} {prior out : SValuation → Prop} {loops : List (OpenLoop (R.source program))}
    (G : RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      (fun pt => B pt ∨ (SoloMember.iteration site.first).holds f.name pt = true) row alive none bound)
    (before : SiteRun (soloCode (R.params program) (R.source program) f p.path) (siteJudge (R.params program) (R.source program) f p.path) row alive g.act e a prior loops)
    (look : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path) e = some s)
    (into : SymCode.into (soloCode (R.params program) (R.source program) f p.path) { fn := f.name, pos := site.first, tag := "header" } =
      .header e acts (alone info))
    (stated : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      { fn := f.name, pos := site.first, tag := "header" } = some head)
    (edge : SiteSteps.SiteEdge row g.act s acts a b prior out)
    {v : SValuation} (common : SitePoint row alive (siteActs s acts) b out v)
    (function : (R.code program).base.source.fn? site.fn = some f)
    (binder : ∀ pi, posInfo f site.first = some pi → n.root = loopBinder pi.stmt site.first)
    (range : ∀ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) →
      CountedRange (siteJudge (R.params program) (R.source program) f p.path) (siteActs s acts) b info n lo hi)
    (fresh : FreshPlacement (siteActs s acts) b (.binding (y,0) n.root)) :
    ∃ root : Entered (R.source program),
      LaunchInput (R.params program) (R.source program) f p site g k.index y row alive b ⟨(y,0), root.region, EnteredCut root⟩ ∧
      RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
        (fun pt => B pt ∨ root.region pt) row alive (some root) bound ∧
      KeepsInputs (siteActs s acts) v root.value ∧
      (∀ node ∈ (siteActs s acts).nodes, node ∈ root.state.nodes) ∧
      root.at_.history = b.history ∧
      root.at_.store.root? (.binding (y,0) n.root) = (ms (j+1)).store.root? (.binding (y,0) n.root) := by
  obtain ⟨_, _, _, _, _, root, _, _, rest⟩ := counted_ground_value birth found loop member G before look into
    stated edge common function binder range fresh
  exact ⟨root, rest⟩

#print axioms counted_ground_value
#print axioms launch_snapshot
#print axioms RunGround.before
#print axioms RunGround.entering
#print axioms counted_ground
end Kernel.SiteEdges


namespace Kernel
open SiteEdges SiteSteps MemberEntry CallProof StateProof

/-- Carry the concrete private header valuation through the selected
visit. The entering point is fixed before either member is chosen.
The inclusion and value agreement cover the entire measured header. -/
theorem SoloMemberSteps.counted_access (steps : SoloMemberSteps)
    {R : Reader} (w : Witness R) {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {permits : HostPermits}
    (accepted : R.Accepts program) (base : R.TrustedBase permits program env start)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {j : Nat} {history : Machine SourcePt → Ledger}
    (recorded : Ledger.OnPrefix (R.started program start received) env ms ss (j+1) history)
    (run : RunTo (R.started program start received) env ms (j+1))
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {k : MemberKey} {site : SourceSite} {p : SitePlace} {f : SourceFn}
    (visit : SoloOffset.Visit (R.started program start received) env (ms j) g k.index p (history (ms j)))
    (launch : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs q visit.strand k)
    (chosen : ss j = .strand st.id) (first : visit.first = ms (j+1))
    (inputs : LaunchInputs w program start received run launch)
    (starter : StarterPremise w program start received env (ms (j+1)) (ms (j+1)) visit.strand k)
    (found : (R.started program start received).code.siteAt g.point = some site)
    (listed : ((R.started program start received).code.launchView g.point).Lists k.index p)
    (full : p.withheld = {}) (fn : (R.source program).fn? p.fn = some f)
    (loop : site.form ≠ .run) (member : p.path[p.depth]? = some (.iteration site.first))
    {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)} {e : SPt} {acts : List (Act (siteStateSetting (R.source program)))}
    {info : HeaderInfo} {n : Counted} {s head : SiteState (R.source program)}
    {a b : ArrivalAt (siteStateSetting (R.source program))} {prior out : SValuation → Prop} {loops : List (OpenLoop (R.source program))}
    (G : RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      (fun pt => B pt ∨ (SoloMember.iteration site.first).holds f.name pt = true) row alive none bound)
    (before : SiteRun (soloCode (R.params program) (R.source program) f p.path) (siteJudge (R.params program) (R.source program) f p.path) row alive g.act e a prior loops)
    (look : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path) e = some s)
    (into : SymCode.into (soloCode (R.params program) (R.source program) f p.path) { fn := f.name, pos := site.first, tag := "header" } =
      .header e acts (alone info))
    (stated : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      { fn := f.name, pos := site.first, tag := "header" } = some head)
    (edge : SiteSteps.SiteEdge row g.act s acts a b prior out)
    {v : SValuation} (common : SitePoint row alive (siteActs s acts) b out v)
    (function : (R.code program).base.source.fn? site.fn = some f)
    (binder : ∀ pi, posInfo f site.first = some pi → n.root = loopBinder pi.stmt site.first)
    (range : ∀ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) →
      CountedRange (siteJudge (R.params program) (R.source program) f p.path) (siteActs s acts) b info n lo hi)
    (fresh : FreshPlacement (siteActs s acts) b (.binding (visit.strand,0) n.root))
    (store : b.store = siteLaunchStore (R.started program start received) env (ms j) g history)
    (trace : b.history = ValidityDigest.ofTrace (ms j).trace)
    {here : SiteState (R.source program)}
    (access : (SoloKey.of (R.params program) (R.source program) p.key f).states.get.lookup p.point = some here) :
    ∃ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      ∃ root final, ActiveAccess (R.params program) f visit root B row alive bound here final ∧
        root.state = head ∧ root.value = launchedValue v b visit.strand n (lo + k.index) ∧
        here.WellFormed = true ∧ (∀ node ∈ head.nodes, node ∈ here.nodes) ∧
        KeepsInputs head (launchedValue v b visit.strand n (lo + k.index)) final := by
  have birth := MemberEntry.launchValues w accepted base run launch inputs
  obtain ⟨lo, hi, refs, inside, caller, root, state, value, entry, ground, _⟩ :=
    counted_ground_value birth found loop member G before look into stated edge common function binder range fresh
  obtain ⟨final, reached⟩ := steps.access (root := root) (B := B) w accepted base recorded run visit launch chosen first inputs starter
    found listed full fn entry store trace ground access
  refine ⟨lo, hi, refs, inside, caller, root, final, reached, state, value, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, point, begun, _⟩ := reached
  obtain ⟨_, nodes, kept⟩ := begun root rfl
  rw [← state, ← value]
  exact ⟨point.measured.wf.wellFormed, nodes, kept⟩

#print axioms SoloMemberSteps.counted_access

/-- The renamed launch snapshot retains the original entry and joins. -/
noncomputable def SiteEdges.atLaunch {src : Source} (c : Started SiteCode) (env : Env)
    (m : Machine SourcePt) (g : Frame SourcePt) (history : Machine SourcePt → Ledger)
    (raw : ArrivalAt (siteStateSetting src)) (place : String → Option Place) :
    ArrivalAt (siteStateSetting src) :=
  { raw with
    place := place
    store := siteLaunchStore c env m g history
    history := ValidityDigest.ofTrace m.trace }

/-- Use the original range and valuation for the actual indexed visit.
The entering edge must end at the launch snapshot and admit the
relocated valuation. No equality with the raw machine store is needed. -/
theorem SoloMemberSteps.placed_access (steps : SoloMemberSteps)
    {R : Reader} (w : Witness R) {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {permits : HostPermits}
    (accepted : R.Accepts program) (base : R.TrustedBase permits program env start)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {j : Nat} {history : Machine SourcePt → Ledger}
    (recorded : Ledger.OnPrefix (R.started program start received) env ms ss (j+1) history)
    (run : RunTo (R.started program start received) env ms (j+1))
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {k : MemberKey} {site : SourceSite} {p : SitePlace} {f : SourceFn}
    (visit : SoloOffset.Visit (R.started program start received) env (ms j) g k.index p (history (ms j)))
    (launch : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs q visit.strand k)
    (chosen : ss j = .strand st.id) (first : visit.first = ms (j+1))
    (inputs : LaunchInputs w program start received run launch)
    (starter : StarterPremise w program start received env (ms (j+1)) (ms (j+1)) visit.strand k)
    (found : (R.started program start received).code.siteAt g.point = some site)
    (listed : ((R.started program start received).code.launchView g.point).Lists k.index p)
    (full : p.withheld = {}) (fn : (R.source program).fn? p.fn = some f)
    (loop : site.form ≠ .run) (member : p.path[p.depth]? = some (.iteration site.first))
    {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)} {e : SPt} {acts : List (Act (siteStateSetting (R.source program)))}
    {info : HeaderInfo} {n : Counted} {s head : SiteState (R.source program)}
    {a raw : ArrivalAt (siteStateSetting (R.source program))} {prior out : SValuation → Prop} {loops : List (OpenLoop (R.source program))}
    (G : RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      (fun pt => B pt ∨ (SoloMember.iteration site.first).holds f.name pt = true) row alive none bound)
    (before : SiteRun (soloCode (R.params program) (R.source program) f p.path) (siteJudge (R.params program) (R.source program) f p.path) row alive g.act e a prior loops)
    (look : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path) e = some s)
    (into : SymCode.into (soloCode (R.params program) (R.source program) f p.path) { fn := f.name, pos := site.first, tag := "header" } =
      .header e acts (alone info))
    (stated : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      { fn := f.name, pos := site.first, tag := "header" } = some head)
    {v : SValuation} {rawPrior : SValuation → Prop}
    (original : SitePoint row alive (siteActs s acts) raw rawPrior v)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = raw.place r)
    (free : ∀ node ∈ (siteActs s acts).nodes, ∀ r ∈ changed, r ∉ node.placeRoots)
    (roots : LaunchReads (siteActs s acts) raw v (ms j) g place)
    (edge : SiteSteps.SiteEdge row g.act s acts a
      (SiteEdges.atLaunch (R.started program start received) env (ms j) g history raw place) prior out)
    (admitted : out { v with place := place })
    (function : (R.code program).base.source.fn? site.fn = some f)
    (binder : ∀ pi, posInfo f site.first = some pi → n.root = loopBinder pi.stmt site.first)
    (range : ∀ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) →
      CountedRange (siteJudge (R.params program) (R.source program) f p.path) (siteActs s acts) raw info n lo hi)
    (fresh : FreshPlacement (siteActs s acts) (SiteEdges.atLaunch (R.started program start received) env (ms j) g history raw place)
      (.binding (visit.strand,0) n.root))
    {here : SiteState (R.source program)}
    (access : (SoloKey.of (R.params program) (R.source program) p.key f).states.get.lookup p.point = some here) :
    let b := (SiteEdges.atLaunch (R.started program start received) env (ms j) g history raw place)
    ∃ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      ∃ root final, ActiveAccess (R.params program) f visit root B row alive bound here final ∧
        root.state = head ∧ root.value = launchedValue { v with place := place } b visit.strand n (lo + k.index) ∧
        (∀ node ∈ (siteActs s acts).nodes, node ∈ root.state.nodes) ∧
        KeepsInputs (siteActs s acts) v root.value ∧ KeepsInputs (siteActs s acts) v final := by
  let b := (SiteEdges.atLaunch (R.started program start received) env (ms j) g history raw place)
  obtain ⟨moved, kept⟩ := launch_point (c := R.started program start received) (env := env)
    history original place changed away free roots
  have common : SitePoint row alive (siteActs s acts) b out { v with place := place } :=
    ⟨⟨moved.measured.wf, admitted, moved.measured.stores, moved.measured.covered,
      moved.measured.typed, moved.measured.holds, moved.measured.carried⟩, moved.typed, moved.values⟩
  have birth := MemberEntry.launchValues w accepted base run launch inputs
  obtain ⟨lo, hi, refs, inside, caller, root, state, value, entry, ground, child, nodes, _⟩ :=
    counted_ground_value birth found loop member G before look into stated edge common function binder
      (fun l h r t eq => kept_range G.rules original.measured.covered common.measured.covered kept (range l h r t eq)) fresh
  obtain ⟨final, reached⟩ := steps.access (root := root) (B := B) w accepted base recorded run visit launch chosen first inputs starter
    found listed full fn entry rfl rfl ground access
  have through := Identities.keeps_trans kept child
  refine ⟨lo, hi, refs, inside, caller, root, final, reached, state, value, nodes, through, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, begun, _⟩ := reached
  obtain ⟨wf, _, last⟩ := begun root rfl
  exact Identities.keeps_trans through (Identities.keeps_down original.measured.wf.wellFormed wf nodes last)

#print axioms SoloMemberSteps.placed_access

/-- The table and run before one side of a counted comparison.
The two tables may follow different paths below the same launch. -/
structure SiteEdges.CountedSide {src : Source} (prm : RowParams) (f : SourceFn)
    (site : SourceSite) (p : SitePlace) (k : Nat) (id : ActId) (B : SPt → Prop)
    (row : List RowEntry) (alive : String → Prop) (bound : List (String × Owned))
    (e : SPt) (s : SiteState src) (acts : List (Act (siteStateSetting src))) (info : HeaderInfo)
    (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop)
    (head here : SiteState src) (view : SiteView SitePlace) : Prop where
  listed : view.Lists k p
  full : p.withheld = {}
  fn : src.fn? p.fn = some f
  member : p.path[p.depth]? = some (.iteration site.first)
  ground : RunGround prm src f p.path (siteJudge prm src f p.path)
    (fun pt => B pt ∨ (SoloMember.iteration site.first).holds f.name pt = true) row alive none bound
  before : ∃ loops, SiteRun (soloCode prm src f p.path) (siteJudge prm src f p.path) row alive id e a prior loops
  look : codeAt prm src f p.path (siteJudge prm src f p.path) e = some s
  into : SymCode.into (soloCode prm src f p.path) { fn := f.name, pos := site.first, tag := "header" } =
    .header e acts (alone info)
  stated : codeAt prm src f p.path (siteJudge prm src f p.path)
    { fn := f.name, pos := site.first, tag := "header" } = some head
  access : (SoloKey.of prm src p.key f).states.get.lookup p.point = some here

/-- Identify the entire measured header, including the new counter
node and the nodes added by the endpoint and measure reads. -/
theorem SiteEdges.CountedSide.measuredHeader {src : Source} {prm : RowParams} {f : SourceFn}
    {site : SourceSite} {p : SitePlace} {k : Nat} {id : ActId} {B : SPt → Prop}
    {row : List RowEntry} {alive : String → Prop} {bound : List (String × Owned)}
    {e : SPt} {s head here : SiteState src} {acts : List (Act (siteStateSetting src))}
    {info : HeaderInfo} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop}
    {view : SiteView SitePlace}
    (side : CountedSide prm f site p k id B row alive bound e s acts info a prior head here view) :
    head = (header _ (siteJudge prm src f p.path) (siteActs s acts) (alone info)).readMeasures := by
  refine made_at side.ground.formed.listed.once side.stated side.into
    (raw := header _ (siteJudge prm src f p.path) (siteActs s acts) (alone info)) ?_
  change ((codeAt prm src f p.path (siteJudge prm src f p.path) e).map (fun st => siteActs st acts)).map _ = _
  rw [side.look]
  rfl

/-- Each side keeps its own installed value even if the binding
subsequently receives a new version. -/
structure SiteEdges.InstalledHeader {src : Source} (head here : SiteState src)
    (common final : SValuation) (b : ArrivalAt (siteStateSetting src)) (y : StrandId)
    (n : Counted) (z : Int) : Prop where
  formed : head.WellFormed = true
  access : here.WellFormed = true
  nonnegative : 0 ≤ z
  bounded : z < 2^64
  nodes : ∀ node ∈ head.nodes, node ∈ here.nodes
  kept : KeepsInputs head (launchedValue common b y n z) final
  choices : ∀ key, head.namesJoin key = true → final.took key = common.took key ∧ here.namesJoin key = true

theorem SiteEdges.ActiveAccess.installed {src : Source} {prm : RowParams} {f : SourceFn}
    {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {g : Frame SourcePt}
    {k : Nat} {p : SitePlace} {history : Ledger} {visit : SoloOffset.Visit c env m g k p history}
    {root : Entered src} {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)} {head here : SiteState src} {common final : SValuation}
    {b : ArrivalAt (siteStateSetting src)} {n : Counted} {z : Int}
    (h : ActiveAccess prm f visit root B row alive bound here final)
    (state : root.state = head) (value : root.value = launchedValue common b visit.strand n z)
    (low : 0 ≤ z) (high : z < 2^64) :
    InstalledHeader head here common final b visit.strand n z := by
  have choices := h.named
  obtain ⟨_, _, _, _, _, _, _, _, _, point, begun, _⟩ := h
  obtain ⟨formed, nodes, kept⟩ := begun root rfl
  rw [state] at formed nodes kept
  rw [value] at kept
  unfold NamedChoices at choices
  rw [state, value] at choices
  exact ⟨formed, point.measured.wf.wellFormed, low, high, nodes, kept, choices⟩

#print axioms SiteEdges.CountedSide.measuredHeader
#print axioms SiteEdges.ActiveAccess.installed

/-- What the selected access valuation preserves about the state
before the private binder was installed. -/
structure SiteEdges.LaunchChoices {src : Source} (entry : SiteState src) (original final : SValuation) : Prop where
  same : ∀ key, entry.namesJoin key = true → final.took key = original.took key
  facts : ∀ f ∈ entry.facts, final.holds f.cond = original.holds f.cond
  records : ∀ e ∈ entry.joins, final.holds e.1 = original.holds e.1
  chosen : final.choosesIn entry

theorem SiteEdges.CountedSide.launchChoices {src : Source} {prm : RowParams} {f : SourceFn}
    {site : SourceSite} {p : SitePlace} {k : Nat} {id : ActId} {B : SPt → Prop}
    {row : List RowEntry} {alive : String → Prop} {bound : List (String × Owned)}
    {e : SPt} {s head here : SiteState src} {acts : List (Act (siteStateSetting src))}
    {info : HeaderInfo} {a raw b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop}
    {view : SiteView SitePlace} {v final : SValuation} {place : String → Option Place}
    {y : StrandId} {n : Counted} {z : Int}
    (side : CountedSide prm f site p k id B row alive bound e s acts info a prior head here view)
    (wf : Extend.WF (siteActs s acts)) (cover : CoversUnder _ (siteActs s acts) raw v)
    (formed : (alone info).formedIn (siteActs s acts) [] = true)
    (installed : InstalledHeader head here { v with place := place } final b y n z) :
    LaunchChoices (siteActs s acts) v final := by
  have laws := side.ground.rules.laws
  have carry := (Carries.refl wf).header laws (siteJudge prm src f p.path) formed
  have more := Extend.readMeasures_more laws carry.wf
  have allNames := carry.adds more.quiet.adds more.wf
  have same : ∀ key, (siteActs s acts).namesJoin key = true → final.took key = v.took key := by
    intro key used
    refine (installed.choices key ?_).1
    rw [side.measuredHeader]
    exact DescribeProof.Headers.names_join allNames.nodes allNames.records used
  have records : ∀ r ∈ (siteActs s acts).joins, final.holds r.1 = v.holds r.1 := by
    intro r mem
    exact holds_of_took r.1 fun t ht => same t.join ((namesJoin_of_join (st := siteActs s acts) mem).2 t ht)
  refine ⟨same, ?_, records, ?_⟩
  · intro fact mem
    exact holds_of_took fact.cond fun t ht => same t.join (namesJoin_of_fact (st := siteActs s acts) mem t ht)
  · intro r mem active
    rw [records r mem] at active
    obtain ⟨i, listed, took⟩ := cover.2.2.1 r mem active
    exact ⟨i, listed, (same r.2.1 (namesJoin_of_join (st := siteActs s acts) mem).1).trans took⟩

#print axioms SiteEdges.CountedSide.launchChoices

/-- Two indexed visits from a single recorded launch. The interpretation
before renaming and the incoming edge are shared. The bounds on each
private binder come from that member's own birth. -/
theorem SoloMemberSteps.placed_pair (steps : SoloMemberSteps)
    {R : Reader} (w : Witness R) {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {permits : HostPermits}
    (accepted : R.Accepts program) (base : R.TrustedBase permits program env start)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {j : Nat} {history : Machine SourcePt → Ledger}
    (recorded : Ledger.OnPrefix (R.started program start received) env ms ss (j+1) history)
    (run : RunTo (R.started program start received) env ms (j+1))
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {k l : MemberKey} {site : SourceSite} {p t : SitePlace} {f : SourceFn}
    (left : SoloOffset.Visit (R.started program start received) env (ms j) g k.index p (history (ms j)))
    (right : SoloOffset.Visit (R.started program start received) env (ms j) g l.index t (history (ms j)))
    (L : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs q left.strand k)
    (M : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs q right.strand l)
    (chosen : ss j = .strand st.id) (first : left.first = ms (j+1))
    (inputsL : LaunchInputs w program start received run L)
    (inputsR : LaunchInputs w program start received run M)
    (startL : StarterPremise w program start received env (ms (j+1)) (ms (j+1)) left.strand k)
    (startR : StarterPremise w program start received env (ms (j+1)) (ms (j+1)) right.strand l)
    (found : (R.started program start received).code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {B C : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
    {bound : List (String × Owned)} {e : SPt} {acts : List (Act (siteStateSetting (R.source program)))}
    {info : HeaderInfo} {n : Counted} {s h₁ h₂ u₁ u₂ : SiteState (R.source program)}
    {a raw : ArrivalAt (siteStateSetting (R.source program))} {prior out : SValuation → Prop}
    (one : CountedSide (R.params program) f site p k.index g.act B row alive bound e s acts info a prior h₁ u₁
      ((R.started program start received).code.launchView g.point))
    (two : CountedSide (R.params program) f site t l.index g.act C row alive bound e s acts info a prior h₂ u₂
      ((R.started program start received).code.launchView g.point))
    {v : SValuation} {rawPrior : SValuation → Prop}
    (original : SitePoint row alive (siteActs s acts) raw rawPrior v)
    (place : String → Option Place) (changed : List String)
    (away : ∀ r ∉ changed, place r = raw.place r)
    (free : ∀ node ∈ (siteActs s acts).nodes, ∀ r ∈ changed, r ∉ node.placeRoots)
    (roots : LaunchReads (siteActs s acts) raw v (ms j) g place)
    (edge : SiteSteps.SiteEdge row g.act s acts a
      (SiteEdges.atLaunch (R.started program start received) env (ms j) g history raw place) prior out)
    (admitted : out { v with place := place })
    (function : (R.code program).base.source.fn? site.fn = some f)
    (binder : ∀ pi, posInfo f site.first = some pi → n.root = loopBinder pi.stmt site.first)
    (range : ∀ path ∈ [p.path, t.path], ∀ lo hi refs inside,
      g.point.caller = some (.launch (some (lo,hi)) refs inside) →
      CountedRange (siteJudge (R.params program) (R.source program) f path) (siteActs s acts) raw info n lo hi)
    (fresh : ∀ y ∈ [left.strand, right.strand], FreshPlacement (siteActs s acts)
      (SiteEdges.atLaunch (R.started program start received) env (ms j) g history raw place) (.binding (y,0) n.root)) :
    let c := R.started program start received
    let b := SiteEdges.atLaunch c env (ms j) g history raw place
    let common := { v with place := place }
    ∃ lo hi refs inside, g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
      ∃ x y vl vr,
        ActiveAccess (R.params program) f left x B row alive bound u₁ vl ∧
        ActiveAccess (R.params program) f right y C row alive bound u₂ vr ∧
        x.value = launchedValue common b left.strand n (lo + k.index) ∧
        y.value = launchedValue common b right.strand n (lo + l.index) ∧
        InstalledHeader h₁ u₁ common vl b left.strand n (lo + k.index) ∧
        InstalledHeader h₂ u₂ common vr b right.strand n (lo + l.index) ∧
        KeepsInputs (siteActs s acts) v vl ∧ KeepsInputs (siteActs s acts) v vr ∧
        OffsetsSeen c env left.strand p.fn p.offsets (ms (j+1)) (history (ms (j+1))) left.last left.seen left.ledger ∧
        OffsetsSeen c env right.strand t.fn t.offsets (ms (j+1)) (history (ms (j+1))) right.last right.seen right.ledger ∧
        (∀ node ∈ (siteActs s acts).nodes,
          contentIn (evalAll _ vl u₁) node.name = contentIn (evalAll _ vr u₂) node.name) ∧
        LaunchChoices (siteActs s acts) v vl ∧ LaunchChoices (siteActs s acts) v vr ∧
        ∀ node ∈ (siteActs s acts).nodes, ∀ key, node.namesJoin key = true →
          vl.took key = v.took key ∧ vr.took key = v.took key := by
  have reach := run.reaches (Nat.zero_le j) (Nat.le_succ j)
  rw [run.1] at reach
  have second := (left.same_first reach right).symm.trans first
  obtain ⟨_, beforeL⟩ := one.before
  obtain ⟨_, beforeR⟩ := two.before
  obtain ⟨lo, hi, refs, inside, caller, x, vl, al, headL, xl, subL, fromL, keepL⟩ :=
    steps.placed_access w accepted base recorded run left L chosen first inputsL startL found one.listed
      one.full one.fn loop one.member one.ground beforeL one.look one.into one.stated original
      place changed away free roots edge admitted function binder (range p.path (by simp)) (fresh left.strand (by simp)) one.access
  obtain ⟨lo', hi', refs', inside', caller', y, vr, ar, headR, yr, subR, fromR, keepR⟩ :=
    steps.placed_access w accepted base recorded run right M chosen second inputsR startR found two.listed
      two.full two.fn loop two.member two.ground beforeR two.look two.into two.stated original
      place changed away free roots edge admitted function binder (range t.path (by simp)) (fresh right.strand (by simp)) two.access
  obtain ⟨_, _, _, _, _, _, _, _, callL, _, _, _, lowL, highL⟩ :=
    (MemberEntry.launchValues w accepted base run L inputsL).iteration site found loop
  obtain ⟨_, _, _, _, _, _, _, _, callR, _, _, _, lowR, highR⟩ :=
    (MemberEntry.launchValues w accepted base run M inputsR).iteration site found loop
  have eqL := caller.symm.trans callL
  cases eqL
  have eqR := caller'.symm.trans callR
  cases eqR
  have installedL := al.installed headL xl lowL highL
  have installedR := ar.installed headR yr lowR highR
  have eq := caller.symm.trans caller'
  cases eq
  obtain ⟨_, pathL, pathR, same⟩ := al.paired ar reach original.measured.wf.wellFormed subL subR fromL fromR
  have post : history (ms (j+1)) = (history (ms j)).handoff (R.started program start received).code
      (ms j) g (ms (j+1)) := by
    rw [L.handoff_eq, recorded.recorded (j+1) (Nat.le_refl _), recorded.recorded j (Nat.le_succ _),
      Ledger.along, chosen]
  rw [first, ← post] at pathL pathR
  have choicesL := one.launchChoices original.measured.wf original.measured.covered
    (range p.path (by simp) lo hi refs inside caller).formed installedL
  have choicesR := two.launchChoices original.measured.wf original.measured.covered
    (range t.path (by simp) lo hi refs inside caller).formed installedR
  refine ⟨_, _, _, _, caller, x, y, vl, vr, al, ar, xl, yr, installedL, installedR, keepL, keepR,
    pathL, pathR, same, choicesL, choicesR, ?_⟩
  intro node mem key used
  have named : (siteActs s acts).namesJoin key = true := by
    simp only [State.namesJoin, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨node, mem, used⟩
  exact ⟨choicesL.same key named, choicesR.same key named⟩

#print axioms SoloMemberSteps.placed_pair

/-- The first statement and each redirected sibling start with the
chosen valuation. The empty edge to a later sibling reads measures
without changing the arrival or any earlier node. -/
theorem SoloMemberSteps.statement_access (steps : SoloMemberSteps)
    {R : Reader} (w : Witness R) {program : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {permits : HostPermits}
    (accepted : R.Accepts program) (base : R.TrustedBase permits program env start)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {j : Nat} {history : Machine SourcePt → Ledger}
    (recorded : Ledger.OnPrefix (R.started program start received) env ms ss (j+1) history)
    (run : RunTo (R.started program start received) env ms (j+1))
    {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {k : MemberKey} {site : SourceSite} {p : SitePlace} {f : SourceFn}
    (visit : SoloOffset.Visit (R.started program start received) env (ms j) g k.index p (history (ms j)))
    (launch : MemberLaunch (R.started program start received) env ms (j+1) j st g es cs q visit.strand k)
    (chosen : ss j = .strand st.id) (first : visit.first = ms (j+1))
    (inputs : LaunchInputs w program start received run launch)
    (starter : StarterPremise w program start received env (ms (j+1)) (ms (j+1)) visit.strand k)
    (found : (R.started program start received).code.siteAt g.point = some site)
    (listed : ((R.started program start received).code.launchView g.point).Lists k.index p)
    (full : p.withheld = {}) (fn : (R.source program).fn? p.fn = some f)
    {pos : SPos} (form : site.form = .run) (atIndex : site.positions[k.index]? = some pos)
    (member : p.path[p.depth]? = some (.statement site.first pos))
    {B : SPt → Prop} {row : List RowEntry} {alive : String → Prop} {bound : List (String × Owned)}
    {s startState : SiteState (R.source program)} {b : ArrivalAt (siteStateSetting (R.source program))}
    {prior : SValuation → Prop} {loops : List (OpenLoop (R.source program))} {v : SValuation}
    (G : RunGround (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      (fun pt => B pt ∨ (SoloMember.statement site.first pos).holds f.name pt = true) row alive none bound)
    (before : SiteRun (soloCode (R.params program) (R.source program) f p.path)
      (siteJudge (R.params program) (R.source program) f p.path) row alive g.act
      { fn := f.name, pos := site.first } b prior loops)
    (look : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      { fn := f.name, pos := site.first } = some s)
    (common : SitePoint row alive s b prior v)
    (redirect : site.first ≠ pos → SymCode.into (soloCode (R.params program) (R.source program) f p.path)
      ({ fn := f.name, pos } : SPt) = .step { fn := f.name, pos := site.first } [])
    (stated : codeAt (R.params program) (R.source program) f p.path (siteJudge (R.params program) (R.source program) f p.path)
      { fn := f.name, pos } = some startState)
    (store : b.store = siteLaunchStore (R.started program start received) env (ms j) g history)
    (trace : b.history = ValidityDigest.ofTrace (ms j).trace)
    {here : SiteState (R.source program)}
    (access : (SoloKey.of (R.params program) (R.source program) p.key f).states.get.lookup p.point = some here) :
    ∃ root final, ActiveAccess (R.params program) f visit root B row alive bound here final ∧
      root.at_ = b ∧ root.value = v ∧ root.state = startState ∧
      here.WellFormed = true ∧ (∀ node ∈ s.nodes, node ∈ here.nodes) ∧ KeepsInputs s v final := by
  have startPoint : SitePoint row alive startState b prior v ∧ ∀ node ∈ s.nodes, node ∈ startState.nodes := by
    by_cases eq : site.first = pos
    · rw [← eq] at stated
      obtain rfl := Option.some.inj (look.symm.trans stated)
      exact ⟨common, fun _ hn => hn⟩
    · obtain rfl := made_at G.formed.listed.once stated (redirect eq) (raw := s) (by
        change (codeAt (R.params program) (R.source program) f p.path
          (siteJudge (R.params program) (R.source program) f p.path)
          { fn := f.name, pos := site.first }).map (fun st => siteActs st []) = some s
        rw [look]
        rfl)
      exact ⟨common.close G.rules, (Extend.readMeasures_more G.rules.laws common.measured.wf).quiet.adds.nodes⟩
  let root : Entered (R.source program) := ⟨{ fn := f.name, pos }, startState, b, prior, v,
    fun pt => (SoloMember.statement site.first pos).holds f.name pt = true⟩
  have ground : RunGround (R.params program) (R.source program) f p.path
      (siteJudge (R.params program) (R.source program) f p.path)
      (fun pt => B pt ∨ root.region pt) row alive (some root) bound := by
    refine ⟨G.reads, G.rules, G.listed, G.flat, G.starts, G.runs, G.formed, G.checks, ?_⟩
    intro other eq
    cases Option.some.inj eq
    exact ⟨stated, startPoint.1⟩
  obtain ⟨final, reached⟩ := steps.access (root := root) (B := B) w accepted base recorded run visit launch chosen
    first inputs starter found listed full fn (.statement form atIndex member before) store trace ground access
  refine ⟨root, final, reached, rfl, rfl, rfl, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, point, begun, _⟩ := reached
  obtain ⟨wf, nodes, kept⟩ := begun root rfl
  exact ⟨point.measured.wf.wellFormed, fun n hn => nodes n (startPoint.2 n hn),
    Identities.keeps_down common.measured.wf.wellFormed wf startPoint.2 kept⟩

#print axioms SoloMemberSteps.statement_access
end Kernel
