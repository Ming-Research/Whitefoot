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
theorem outerStep (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (outer : f.point.inside = none)
    (free : L.owed f.act = none) (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  refine listed.freeStep past run step live free
    (listed.ordinaryMoves past run live away ?_ (SiteCode.hasRunRows.rows rows) texts ?_)
  · intro v role
    simp [SourcePt.inside, role] at outer
  · intro _ _ _ _ unused
    obtain ⟨_, _, _, _, inside, _⟩ := unused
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

/-- Local member steps, including the leave phase of a nested run,
use the actual row to supply the unmodified destination. -/
theorem localMember {v : MemberAt} {fn : SourceFn}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (ordinary : f.point.phase ≠ memberReturnPhase)
    (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source)
    (known : c.code.base.source.fn? f.point.fn = some fn)
    (goes : (∃ p, ctl = .goto p) ∨ ∃ ends rel p, ctl = .scopeExit ends rel p) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  obtain ⟨q, transfer, plain, edge⟩ :=
    memberRowEdge rows texts known run away role member ordinary goes
  exact listed.memberNext past run step live away role ordinary transfer plain edge

#print axioms freeStep
#print axioms outerStep
#print axioms freeReturn
#print axioms localMember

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
    unfold Ledger.step Ledger.stepIn Ledger.stepFrame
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
that member's own output list. Check resolved names in the same function. -/
def SiteCode.nestedOutputs (code : SiteCode) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    let reads := FnReads.of code.base.params code.base.source fn
    code.sites.all fun outer => outer.fn != s.fn || outer.solo.all fun parent =>
      parent.region == s.first || !parent.region.isPrefixOf s.first || s.solo.all fun child =>
        (reads.outputs child).all fun r => (reads.outputs parent).contains r

/-- Source information to carry with a run member, even if it owes
nothing. In particular the bound names do not change at a nested site. -/
def MemberAt.RunOrigin (v : MemberAt) (code : SiteCode) : Prop :=
  ∃ s ∈ code.sites, s.fn = v.fn ∧ ∃ m ∈ s.solo, m.region = v.region ∧
    ∃ fn, code.base.source.fn? v.fn = some fn ∧
      v.bound = (FnReads.of code.base.params code.base.source fn).outputs m

theorem MemberAt.RunOrigin.parent {v : MemberAt} {code : SiteCode} {s : SourceSite}
    {fn : SourceFn} {child : SoloMember} {r : String}
    (origin : v.RunOrigin code) (checked : code.nestedOutputs = true)
    (here : s ∈ code.sites) (found : code.base.source.fn? s.fn = some fn)
    (same : v.fn = s.fn) (within : v.region <+: s.first) (strict : v.region ≠ s.first)
    (member : child ∈ s.solo)
    (out : r ∈ (FnReads.of code.base.params code.base.source fn).outputs child) :
    r ∈ v.bound := by
  obtain ⟨outer, group, name, parent, listed, region, source, lookup, bound⟩ := origin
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
  rw [bound]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp included child member) r out)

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
  unfold MemberAt.next
  split
  · next within =>
    rw [plain]
    intro w inside
    cases Option.some.inj (show some v = some w from inside)
    exact ⟨origin, rfl, List.isPrefixOf_iff_prefix.mp within, fun _ h => by cases h⟩
  · intro w inside
    cases Option.some.inj (show some v = some w from inside)
    exact ⟨origin, rfl, List.prefix_refl _, fun _ h => by cases h⟩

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
  refine ⟨⟨s, mem, rfl, member, child, rfl, fn, found, bound⟩, ?_⟩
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
      exact origin.parent nested mem found same within strict child out)
  exact ⟨owner, plain⟩

#print axioms ReferenceChecks.runOrigin

end Kernel

namespace Kernel.RefersAsListed

/-- At a member return, the launch data account for the destination and
the names. The remaining obligations concern the stored value and the
target at each actual continuation of the recipient. -/
theorem memberReturn {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
    {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (clean : c.code.noAccumulations = true) (origin : v.RunOrigin c.code)
    (delivery : ∀ d, L.owed f.act = some d → v.DueTo f.act d d.recipient ∧
      ∀ name ∈ d.names,
        (∀ value, m.store.root? (.binding f.act name) = some value →
          ∀ p ∈ value.places, ∀ x, p.root ≠ .binding f.act x) ∧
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
    (SiteCode.noAccumulations.direct clean past run.lookup v f.act _)
  intro d due
  obtain ⟨⟨_, names, direct⟩, facts⟩ := delivery d due
  refine ⟨names, ?_⟩
  intro name mem
  exact ⟨(direct name mem).1, (direct name mem).2, facts name mem⟩

#print axioms memberReturn

end Kernel.RefersAsListed
