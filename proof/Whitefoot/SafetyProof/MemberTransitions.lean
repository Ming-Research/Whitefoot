module

public import Whitefoot.SafetyProof.MemberCuts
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
    Transitions c env y p (R.params program) f initial.region row alive (ms (j+1)) initial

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
