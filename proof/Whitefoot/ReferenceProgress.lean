module

public import Whitefoot.ReferenceHistory
public import Whitefoot.ConcurrencyProof.ReplayPlaces
public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.SourceLaunches
public import Whitefoot.ConcurrencyProof.WaitOrigins

/-! # Reference records between launches

The executing frame may leave the stack when it owes no delivery.
A writer instead stays on its strand or hands back its results.
-/

@[expose] public section


namespace Kernel.RefersAsListed

open ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

/-- Without a debt this row cannot discharge any pending name, even
if its control pops the frame. -/
theorem freeStep (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (free : L.owed f.act = none)
    (moves : StandingFrames.LeadsAt (ListedFrame c env n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  refine listed.rowStep past (src := .strand t.id) step live ?_ ?_
  · intro active atRow y hy g hg alive other
    cases Option.some.inj (frame.symm.trans atRow)
    refine (listed y hy g hg).standing (src := .strand t.id) step live ?_ ?_ ?_
    · intro name apart
      exact keepsBeside (c := c) alive (by
        intro z eq
        cases Option.some.inj (frame.symm.trans eq)
        exact other) apart
    · rintro _ _ _ _ _ _ ⟨z, _, _, eq, _, _, _, _, due, _⟩
      cases Option.some.inj (frame.symm.trans eq)
      rw [free] at due
      cases due
    · intro name writer d u input pending _ _ z eq same
      cases Option.some.inj (frame.symm.trans eq)
      have due := pending.facts.2.2.1
      rw [← same, free] at due
      cases due
  · intro st g rest out events control which actual _
    have id : t.id = st.id := by injection which
    have lookup := actual.lookup
    rw [← id] at lookup
    have eq := Option.some.inj (run.lookup.symm.trans lookup)
    subst st
    obtain ⟨rfl, rfl⟩ := List.cons.inj (run.frames.symm.trans actual.frames)
    cases run.row.symm.trans actual.row
    exact moves

/-- No restriction on the control of an ordinary outer row is needed. -/
theorem outerStep (ok : ReferenceSource c.code) (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (outer : f.point.inside = none)
    (free : L.owed f.act = none) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  refine listed.freeStep past run step live free
    (listed.ordinaryMoves past run live away ?_ ok.rows ok.targets ?_)
  · intro v role
    simp [SourcePt.inside, role] at outer
  · intro _ _ _ _ unused
    obtain ⟨_, _, _, _, copy⟩ := unused
    have inside := copy.inside
    rw [outer] at inside
    cases inside

/-- A member with no outstanding output can finish without any
assumption on the values in its store. -/
theorem freeReturn {v : MemberAt} (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (free : L.owed f.act = none) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
  have ret := own_execRow_finishes t.reach
    (v.handBack_finishes f.act (Q := fun k => k = .ret []) rfl) row
  apply listed.freeStep past run step live free
  rw [ret]
  trivial

#print axioms freeStep
#print axioms outerStep
#print axioms freeReturn

end Kernel.RefersAsListed

namespace Kernel

/-- Every member origin has at least one component, including when its
frame shares the launching strand. -/
theorem Followed.noRootMember {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L) (k : MemberKey) : ([], k) ∉ m.members := by
  induction past with
  | start => intro mem; cases mem
  | step _ step ih =>
    intro mem
    obtain ⟨_, _, _, _, _, _, _, _, _, origin, _⟩ := WaitOrigins.fresh step mem ih
    simp at origin

private theorem noRootLookup : ∀ {born : List (StrandId × MemberKey)},
    (∀ k, ([], k) ∉ born) → born.lookup [] = none
  | [], _ => rfl
  | (a, k) :: rest, absent => by
    rw [List.lookup_cons]
    split
    · rename_i eq
      have same : [] = a := eq_of_beq eq
      subst a
      exact (absent k List.mem_cons_self).elim
    · exact noRootLookup (fun key mem => absent key (List.mem_cons_of_mem _ mem))

/-- Only a first activation of a non-root origin can owe an output.
This follows from allocation, independently of the return point. -/
theorem Followed.freeActivation {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L) {a : ActId} (other : a.1 = [] ∨ a.2 ≠ 0) : L.owed a = none := by
  induction past with
  | start => rfl
  | @step m n L src before step ih =>
    have free : ∀ f, c.code.delivery f (n.members.drop m.members.length) a = none := by
      intro f
      have absent := Followed.noRootMember (Followed.step before step)
      rcases other with root | later
      · have missing : (n.members.drop m.members.length).lookup [] = none :=
          noRootLookup (fun k mem => absent k (List.mem_of_mem_drop mem))
        simp [SiteCode.delivery, root, missing]
      · simp [SiteCode.delivery, later]
    unfold Ledger.step Ledger.stepIn
    split
    · split
      · exact ih
      · split
        · simp [ih]
        · dsimp only
          rw [free]
          split
          · unfold Ledger.row
            split
            · split <;> exact ih
            · split
              · split
                · split
                  · simp [Ledger.deliver, ih]
                  · exact ih
                · exact ih
              · exact ih
          · rfl
    · exact ih

#print axioms Followed.freeActivation

/-- A sufficient source check for direct reads and writes at hand-back.
This restricts the groups being certified, not the execution of a site. -/
def SiteCode.noAccumulations (code : SiteCode) : Bool :=
  code.sites.all fun s => (s.cells code.base.params code.base.source).isEmpty

namespace SiteCode.noAccumulations

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt}

def EmptyJoins (m : Machine SourcePt) : Prop :=
  ∀ s x, m.strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next → cells = []

private theorem emptyJoins (check : c.code.noAccumulations = true)
    (reach : Reaches c env (Machine.start c) m) : EmptyJoins m := by
  refine reaches_invariant EmptyJoins ?_ ?_ reach
  · intro s x look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  intro a b src past ih step s x look ids cells next mode
  rcases SerialJoins.records past step look with
    same | ⟨y, rfl, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
  · exact ih s x same ids cells next mode
  · rcases entered ids cells next mode with ⟨_, eq⟩ |
      ⟨_, _, _, _, f, fs, store, evs, ctl, _, row, how⟩
    · exact ih s y old ids cells next (eq.symm.trans mode)
    rcases how with ⟨empty, _⟩ | ⟨entries, rfl, _⟩
    · exact empty
    obtain ⟨site, here, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
    have empty : site.cells c.code.base.params c.code.base.source = [] := by
      exact List.isEmpty_iff.mp (List.all_eq_true.mp check site (List.mem_of_find?_eq_some here))
    simp [listed, SourceSite.launchCells, empty]
  · exact (never ids cells next mode).elim
  · rw [run] at mode
    cases mode

/-- A new strand inherits only its starter's redirects when its launch
has no cells. This also covers launches nested on an overlapping strand. -/
theorem redirects (check : c.code.noAccumulations = true)
    (reach : Reaches c env (Machine.start c) m) : ∀ t ∈ m.strands, t.redirect = [] := by
  refine reaches_invariant (fun u => ∀ t ∈ u.strands, t.redirect = []) ?_ ?_ reach
  · intro t mem
    cases List.mem_singleton.mp mem
    rfl
  intro a b src past ih step t mem
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, look, fol, all⟩ | same
  · have clean := fol.same.redirect.trans (ih x (List.mem_of_find?_eq_some get))
    rcases all t mem with old | rfl | born
    · exact ih t old
    · exact clean
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · exact empty
    have nil := emptyJoins check (past.tail step) _ X look ids cells next mode
    simp [shape, nil, ReplayPlaces.redirectOf, clean]
  · rw [same] at mem
    exact ih t mem

theorem direct {L : Ledger} (check : c.code.noAccumulations = true)
    (past : Followed c env m L) {t : Strand SourcePt} (look : m.strand? t.id = some t)
    (v : MemberAt) (a : ActId) (names : List String) : v.Direct a t.reach names := by
  apply MemberAt.Direct.no_redirect
  rw [ReplayPlaces.redirectOf]
  exact redirects check past.reached t (List.mem_of_find?_eq_some look)

#print axioms direct

end SiteCode.noAccumulations
end Kernel

namespace Kernel

/-- At every strictly enclosing member, an output of a nested site belongs to
that member's own output list, or is a variable that the member declares.
Check resolved names in the same function. -/
def SiteCode.nestedOutputs (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    let reads := FnReads.of code.base.params code.base.source fn
    code.sites.all fun outer => outer.fn != s.fn || outer.solo.all fun parent =>
      parent.region == s.first || !parent.region.isPrefixOf s.first || s.solo.all fun child =>
        (reads.outputs child).all fun r => (reads.outputs parent).contains r || reads.hides parent r

/-- Source information to carry with a member, even if it owes
nothing. In particular the bound names do not change at a nested site. -/
def MemberAt.RunOrigin (v : MemberAt) (code : SiteCode) : Prop :=
  ∃ s ∈ code.sites, s.fn = v.fn ∧ ∃ m ∈ s.solo, m.region = v.region ∧
    ∃ fn, code.base.source.fn? v.fn = some fn ∧
      v.bound = (FnReads.of code.base.params code.base.source fn).outputs m ∧
      ∀ r, (FnReads.of code.base.params code.base.source fn).hides m r = true → v.seen.lookup r = none

/-- A nested group hands its references back to the member that launches it:
the member keeps each of them or declares it. -/
theorem MemberAt.RunOrigin.parent {v : MemberAt} {code : SiteCode} {s : SourceSite}
    {fn : SourceFn} {child : SoloMember} {r : String}
    (origin : v.RunOrigin code) (checked : code.nestedOutputs = true)
    (here : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn)
    (same : v.fn = s.fn) (within : v.region <+: s.first) (strict : v.region ≠ s.first)
    (member : child ∈ s.solo)
    (out : r ∈ (FnReads.of code.base.params code.base.source fn).outputs child) (act : ActId) :
    v.home act r = act := by
  obtain ⟨outer, group, name, parent, listed, region, source, lookup, bound, hides⟩ := origin
  rw [same, found] at lookup
  cases Option.some.inj lookup
  have all := List.all_eq_true.mp checked s here
  rw [found, Option.any_some] at all
  have part := List.all_eq_true.mp all outer group
  simp only [name, same, bne_self_eq_false, Bool.false_or] at part
  have included := List.all_eq_true.mp part parent listed
  have different : (v.region == s.first) = false := beq_eq_false_iff_ne.mpr strict
  simp only [region, different, List.isPrefixOf_iff_prefix.mpr within, Bool.not_true,
    Bool.false_or] at included
  have one := List.all_eq_true.mp (List.all_eq_true.mp included child member) r out
  unfold MemberAt.home
  rcases Bool.or_eq_true_iff.mp one with kept | hidden
  · have keeps : v.keeps r = true := by
      unfold MemberAt.keeps
      rw [bound, kept, Bool.or_true]
    rw [keeps]
    rfl
  · rw [hides r hidden]
    split <;> rfl

/-- A preparation keeps the exclusion that siteAt checked on the
member row. The launch row itself no longer tests the region. -/
def SourcePt.RunPoint (pt : SourcePt) (code : SiteCode) : Prop :=
  ∀ v, pt.inside = some v → v.RunOrigin code ∧ v.fn = pt.fn ∧ v.region <+: pt.pos ∧
    ∀ refs, pt.caller = some (.launch none refs (some v)) → v.region ≠ pt.pos

namespace SourcePt.RunPoint

variable {code : SiteCode} {pt : SourcePt} {s : SourceSite}

theorem enclosing (point : pt.RunPoint code) (site : code.siteAt pt = some s)
    (form : s.form = .run) (v : MemberAt) (inside : pt.inside = some v) :
    v.RunOrigin code ∧ v.fn = s.fn ∧ v.region <+: s.first ∧ v.region ≠ s.first := by
  obtain ⟨origin, same, within, prepared⟩ := point v inside
  have data := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at data
  rw [data.1.1, data.1.2]
  refine ⟨origin, same, within, ?_⟩
  have enabled := data.2
  cases role : pt.caller with
  | none => simp [SourcePt.inside, role] at inside
  | some caller =>
    cases caller with
    | call _ => simp [SourcePt.inside, role] at inside
    | member w =>
      simp only [SourcePt.inside, role, Option.some.injEq] at inside
      subst w
      simp only [form, role, Bool.and_eq_true, bne_iff_ne, data.1.2] at enabled
      exact enabled.2
    | launch range refs outer =>
      simp only [SourcePt.inside, role] at inside
      subst outer
      cases range with
      | none => exact prepared refs role
      | some _ => simp [form, role] at enabled

theorem prepare (point : pt.RunPoint code) (site : code.siteAt pt = some s)
    (form : s.form = .run) (refs : List (String × Held)) :
    SourcePt.RunPoint {pt with caller := some (.launch none refs pt.inside)} code := by
  intro v inside
  change pt.inside = some v at inside
  obtain ⟨origin, same, within, _⟩ := point v inside
  have data := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at data
  refine ⟨origin, same, within, fun _ _ => ?_⟩
  exact fun eq => (point.enclosing site form v inside).2.2.2 (eq.trans data.1.2.symm)

theorem next {v : MemberAt} (origin : v.RunOrigin code) (plain : pt.caller = none) :
    (v.next pt).RunPoint code := by
  have facts := v.next_plain plain
  intro w inside
  have same : v = w := by simpa [SourcePt.inside, facts.1] using inside
  subst same
  exact ⟨origin, facts.2.1.symm, facts.2.2.1, fun _ role => by rw [facts.1] at role; cases role⟩

/-- Inside a member every row goes on inside it. -/
theorem onward {v : MemberAt} {reads : FnReads} {node : FlowNode} (origin : v.RunOrigin code)
    (lead : reads.Onward node pt) (name : v.fn = reads.f.name) :
    (v.next pt).RunPoint code ∧ (v.next pt).inside = some v := by
  cases within : v.region.isPrefixOf pt.pos with
  | false =>
    have shape : v.next pt =
        { fn := v.fn, pos := v.region, phase := memberReturnPhase, caller := some (.member v) } := by
      simp only [MemberAt.next, within, Bool.false_eq_true, ↓reduceIte]
    rw [shape]
    refine ⟨fun w inside => ?_, rfl⟩
    cases inside
    exact ⟨origin, rfl, List.prefix_refl _, fun _ h => by cases h⟩
  | true =>
    obtain ⟨inside, fn, pos, _, apart, _⟩ := v.next_onward lead name within
    refine ⟨fun w here => ?_, inside⟩
    cases Option.some.inj (inside.symm.trans here)
    exact ⟨origin, name.trans fn.symm, by rw [pos]; exact List.isPrefixOf_iff_prefix.mp within,
      fun _ role => (apart _ _ role).elim⟩

/-- Outside any member there is nothing to record. -/
theorem outer (none_ : pt.inside = none) : pt.RunPoint code := by
  intro v inside
  rw [none_] at inside
  cases inside

end SourcePt.RunPoint

/-- Information fixed at the actual indexed launch. The recipient is
the starter of this launch, including when it is itself a member. -/
def MemberAt.DueTo (v : MemberAt) (own : ActId) (d : ReferenceDelivery) (starter : ActId) : Prop :=
  d.recipient = starter ∧ v.bound = d.names ∧
    ∀ r ∈ d.names, v.owner own r = starter ∧ (Place.binding own r).outsideCopies = true

theorem ReferenceChecks.runOrigin {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
    {cells : List Cell} {next : SourcePt} {j : Nat} {e : SourcePt × Launch.Args}
    {s : SourceSite} {fn : SourceFn} {p : SPos} {pi : PosInfo}
    (checks : ReferenceChecks c.code) (nested : c.code.nestedOutputs = true)
    (past : Followed c env m L) (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (form : s.form = .run) (source : s.solo[j]? = some (.statement s.first p))
    (info : posInfo fn p = some pi)
    (point : f.point.RunPoint c.code) :
    let v := runMember s.fn fn f.point.inside f.act p pi (f.point.refs.map (·.1))
    let a : ActId := (f.origin ++ [(m.counts f.origin).started + j], 0)
    v.RunOrigin c.code ∧ ∀ d, (L.step c.code m (.strand t.id) n).owed a = some d →
      d.member.index = j ∧ v.DueTo a d f.act := by
  let member := SoloMember.statement s.first p
  have mem := List.mem_of_find?_eq_some here
  have child : member ∈ s.solo := List.mem_of_getElem? source
  have sep := (checks.atSite mem found).1
  have agrees := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sep
    (member, j) (List.mk_mem_zipIdx_iff_getElem?.mpr source))).1
  have bound := (FnReads.agreesOnOutputs.run agrees info s.fn f.point.inside f.act
    (f.point.refs.map (·.1))).1
  have indexed : s.solo[if s.form == .run then j else 0]? = some member := by
    simpa only [form, beq_self_eq_true, ↓reduceIte] using source
  have owed := (Ledger.atLaunchEntry past run step live entry here found indexed).2.2.2.2
  have hides : ∀ r, (FnReads.of c.code.base.params c.code.base.source fn).hides member r = true →
      (runMember s.fn fn f.point.inside f.act p pi (f.point.refs.map (·.1))).seen.lookup r = none := by
    intro r hidden
    change (posInfo fn p).any _ = true at hidden
    rw [info, Option.any_some] at hidden
    exact outerNames.lookup_none (by simp at hidden; exact hidden) f.point.inside f.act
  refine ⟨⟨s, mem, rfl, member, child, rfl, fn, found, bound, hides⟩, ?_⟩
  intro d due
  rw [owed] at due
  split at due
  · cases due
  cases Option.some.inj due
  refine ⟨rfl, rfl, bound, ?_⟩
  intro r out
  obtain ⟨owner, _, plain⟩ := FnReads.agreesOnOutputs.direct agrees info s.fn f.point.inside
    f.act (f.origin ++ [(m.counts f.origin).started + j], 0) (f.point.refs.map (·.1)) out (by
      intro v inside
      obtain ⟨origin, same, within, strict⟩ := point.enclosing here form v inside
      exact origin.parent nested mem found same within strict child out f.act)
  exact ⟨owner, plain⟩

/-- An iteration of a counted loop owes nothing. -/
theorem ReferenceChecks.loopOrigin {code : SiteCode} {s : SourceSite} {fn : SourceFn} {pi : PosInfo}
    (checks : ReferenceChecks code) (mem : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn)
    (source : s.solo = [.iteration s.first]) (info : posInfo fn s.first = some pi)
    (inside : Option MemberAt) (act : ActId) (given : List String) :
    (FnReads.of code.base.params code.base.source fn).outputs (.iteration s.first) = [] ∧
      (loopMember s.fn fn inside act s.first pi given).RunOrigin code := by
  have agrees := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checks.atSite mem found).1
    (SoloMember.iteration s.first, 0) (List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [source]; rfl)))).1
  have quiet := FnReads.agreesOnOutputs.loop agrees
  refine ⟨quiet.1, s, mem, rfl, .iteration s.first, by rw [source]; exact List.mem_singleton.mpr rfl, rfl, fn,
    found, ?_, ?_⟩
  · rw [quiet.1]
    exact quiet.2 pi info
  · intro r hidden
    change (posInfo fn s.first).any _ = true at hidden
    rw [info, Option.any_some] at hidden
    exact outerNames.lookup_none (by simp at hidden; exact hidden) inside act

#print axioms ReferenceChecks.runOrigin
#print axioms ReferenceChecks.loopOrigin

end Kernel

namespace Kernel

/-- A counted loop that is a site launches its iterations alone. -/
theorem SourceSite.solo_loop {s : SourceSite} (form : s.form ≠ .run) : s.solo = [.iteration s.first] := by
  unfold SourceSite.solo
  split
  · rename_i isRun
    exact (form isRun).elim
  · rfl

/-- What holds of the next point of a frame at a site: where it has read the
values that its members are given, where it goes on after a group and after a
loop, and at the entry of each member. -/
theorem SiteCode.siteMoves {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {s : SourceSite}
    (run : Launch.Running c env m t f fs store evs ctl) (here : c.code.siteAt f.point = some s)
    {K : ActId → SourcePt → Prop} {old : List ActId} {count : Counts} {added : List (StrandId × MemberKey)}
    (prepare : ∀ refs, s.form = .run →
      ctl = .goto { f.point with caller := some (.launch none refs f.point.inside) } →
      K f.act { f.point with caller := some (.launch none refs f.point.inside) })
    (group : ∀ fn (es : Launch.Entries SourcePt) cells q, c.code.base.source.fn? s.fn = some fn → s.form = .run →
      s.ready fn f.point = true →
      s.positions.mapM (siteMember c.code.base.params c.code.base.source s fn f.point.inside f.act f.point.refs) =
        .ok es →
      ctl = .overlap es cells (backTo f.point.inside q) → q.caller = none →
      K f.act (backTo f.point.inside q) ∧ ∀ (j : Nat) e, es[j]? = some e →
        K (f.origin ++ [count.started + j], 0) e.1)
    (loop : ∀ fn (es : Launch.Entries SourcePt) cells pi (a : Arrival), c.code.base.source.fn? s.fn = some fn →
      s.form ≠ .run → posInfo fn s.first = some pi →
      ctl = .overlap es cells (backTo f.point.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }) →
      K f.act (backTo f.point.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }) ∧
        ∀ (j : Nat) e, es[j]? = some e →
          e.1 = (loopMember s.fn fn f.point.inside f.act s.first pi (f.point.refs.map (·.1))).next
            { fn := s.fn, pos := a.1.1, phase := a.1.2 } →
          K (f.origin ++ [count.started + j], 0) e.1) :
    StandingFrames.LeadsAt K f count old added ctl := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  cases found : c.code.base.source.fn? s.fn with
  | none =>
    simp only [SiteCode.rowAt, here, siteRow, found, execRow] at row
    cases row
  | some fn =>
    by_cases counted : s.form ≠ .run
    · simp only [SiteCode.rowAt, here] at row
      obtain ⟨cells, pi, a, _, _, _, info, _, _, es, eq, members⟩ :=
        own_execRow_finishes t.reach (ReferenceChecks.loopLaunch found counted) row
      have both := loop fn es cells pi a found counted info eq
      rw [eq]
      exact ⟨both.1, fun j e entry _ _ => both.2 j e entry (members e (List.mem_of_getElem? entry))⟩
    have form : s.form = .run := Classical.not_not.mp counted
    cases ready : s.ready fn f.point with
    | false =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      have prep : ∃ refs, ctl = .goto { f.point with caller := some (.launch none refs f.point.inside) } :=
        own_execRow_finishes (Q := fun k => ∃ refs,
          k = .goto { f.point with caller := some (.launch none refs f.point.inside) }) t.reach
          (readRefs_finishes (homeIn f.point.inside f.act)
            (k := fun refs => .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
            (fun refs => .finish _ ⟨refs, rfl⟩) (usedRefs fn s.positions) []) row
      obtain ⟨refs, eq⟩ := prep
      have next := prepare refs form eq
      rw [eq]
      exact next
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · rename_i es made
        split at row
        · cases row
        · simp only [execRow] at row
          injection row with _ _ eq
          have both := group fn es _ _ found form ready made eq.symm rfl
          rw [← eq]
          exact ⟨both.1, fun j e entry _ _ => both.2 j e entry⟩

#print axioms SiteCode.siteMoves

end Kernel

namespace Kernel.RefersAsListed

/-- At a member return, the launch data account for the destination and
the names. The remaining obligations concern the recorded target, which
must outlive the member, and each actual continuation of the recipient. -/
theorem memberReturn {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (origin : v.RunOrigin c.code)
    (delivery : ∀ d, L.owed f.act = some d → v.DueTo f.act d d.recipient ∧
      ∀ name ∈ d.names, L.sends v f.act name = true ∧
        ∀ y ∈ m.strands, ∀ g ∈ y.facing, g.act = d.recipient → Fits L f.act c.code g.point name) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have root := (listed t (List.mem_of_find?_eq_some run.lookup) f facing).1
  have same := root.1 v (by simp [SourcePt.inside, role])
  obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
  have flow : flowOf c.code.base.params c.code.base.source f.point =
      some (RefFlow.of (.of c.code.base.params c.code.base.source fn)) := by
    unfold flowOf
    rw [← same, found]
    rfl
  apply listed.returnStep past run step live away role member last flow
  intro d due
  obtain ⟨⟨_, names, direct⟩, facts⟩ := delivery d due
  refine ⟨names, ?_⟩
  intro name mem
  exact ⟨(direct name mem).1, facts name mem⟩

#print axioms memberReturn

end Kernel.RefersAsListed
