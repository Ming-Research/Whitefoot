module

public import Whitefoot.ReferencePending
public import Whitefoot.ReferenceOutputs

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

/-- A stale copy is confined to a member. The guard also applies to
the launch point following preparation, where the caller tag changes. -/
def UnusedAt (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (L : Ledger)
    (a : ActId) (pt : SourcePt) (w : RefFlow) (r : String) : Prop :=
  ∃ member v input, InheritedReference c env r m L a member input ∧
    pt.inside = some v ∧ v.keeps r = false ∧ pt.pos ∈ member.positions w.reads.f ∧
    w.reads.untouched c.code.sites member r = true ∧
    ∀ site, c.code.siteAt pt = some site → site.form = .run → member.region ≠ pt.pos

theorem UnusedAt.excludes (unused : UnusedAt c env m L a pt w r) :
    r ∉ usedRefs w.reads.f [pt.pos] ∧ (w.reads.stepAt w.names (w.nodeAt pt)).through ≠ some r ∧
    (∀ v, pt.inside = some v → r ∉ v.bound) ∧
    (∀ site, c.code.siteAt pt = some site → r ∉ usedRefs w.reads.f site.positions) := by
  obtain ⟨member, v, _, _, inside, keeps, pos, safe, guard⟩ := unused
  obtain ⟨use, through, nested⟩ := FnReads.untouched.at_position safe pos
  refine ⟨use, through w.names (w.nodeAt pt).2, ?_, ?_⟩
  · intro y role mem
    cases Option.some.inj (inside.symm.trans role)
    simp [MemberAt.keeps, mem] at keeps
  · intro site here
    have data := List.find?_some here
    simp only [Bool.and_eq_true, beq_iff_eq] at data
    exact nested site (List.mem_of_find?_eq_some here) data.1.2 (guard site here)

/-- The pending case is witnessed by an actual launch interval. It
cannot be invoked merely because a frame faces a later statement. -/
def RefersAsListed (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (L : Ledger) : Prop :=
  StandingFrames.On (fun act point => point.Rooted ∧
    ((∀ b, point.caller ≠ some (.call b)) →
    (∀ v, point.caller = some (.member v) → point.phase ≠ memberReturnPhase) →
    ∀ flow, flowOf c.code.base.params c.code.base.source point = some flow → flow.closed = true →
    ∀ name, (L.now flow.reads act name).target ∈ flow.at_ (flow.nodeAt point) name ∨
      (∃ writer d u input, ReferenceDelivery.Pending c env name m L writer d u input ∧ d.recipient = act) ∨
      UnusedAt c env m L act point flow name)) m

theorem RefersAsListed.of_all
    (all : StandingFrames.On (FollowedRefs.Listed c.code.base.params c.code.base.source L) m) :
    RefersAsListed c env m L := by
  intro y hy g hg
  obtain ⟨rooted, listed⟩ := all y hy g hg
  exact ⟨rooted, fun calls ends flow found closed name => .inl (listed calls ends flow found closed name)⟩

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

#print axioms InheritedReference.record
#print axioms UnusedAt.excludes
#print axioms RefersAsListed.launchInput

end Kernel
