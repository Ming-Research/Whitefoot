module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.JoinChildWalk

/-! # Where a child's accesses lie over its isolated run (#1595, #1644)

The shared statement is `MemberChildSources` in `ConcurrencyLemmas.lean`, a
premise of `memberJoinInputs_of` in `JoinInputs.lean` and of
`memberJoinOrder_of` in `JoinOrder.lean`. This file proves it
(`memberChildSources`), field by field:

* `newKey`, `starts`: an entry's strand of the launch is new at it, so the
  member `MemberPosition` names is the launch's own (`MemberSite.Starts`),
  which `ObligationsSound`, `MemberSite.Contributions` and the solo
  invariants all take;
* `members`: the run keeps the members the launch lists (`ChildSources.members`);
* `targets`: no access of the run overlaps a target (`ChildSources.targets`);
* `events`, `origin`: every event the run appends is of the child's strand
  under an origin the child is a prefix of (`ChildSources.origin`);
* the cover: `ObligationsSound`'s conclusion at the run's last machine applies
  to each access of the run that is not an object's cleanup, and `origin`
  gives the premise (`JoinSiblingsApart.childCover`, `coverAt`). It is a
  lemma of #1598, not a field: its `EnclosingCover` covers each taken member of
  the launch below the child, as `members` keeps them (#1597,
  `JoinLaunchInputs.childCovered`);
* `siblings`: the cover gives each access either storage the child owns,
  which no other entry of the launch owns, or storage no member of the same
  site owns (`ChildSources.siblings`);
* `own`, `held`, `kept`, `cells`: the walk of `JoinChildWalk.lean` (`walkOf`)
  puts each access of the run that is no object's cleanup at a place the
  child's redirects give, with any object state in the starter's holding, or
  at the root of an object the child's subtree created after the launch. The
  child's redirects send each cell to one of its copies ahead of the
  starter's redirects (`Launch.childRecord`), so such a place is a copy, which
  the child owns, or a place the starter's redirects give, and it lies under
  no cell. `cells` is stated of accesses outside the child's own storage, all
  its one reader `JoinSiblingsApart.pairApart` uses: the walk does not exclude
  a creation write of an object's root under a cell that names the state of
  an object the launch does not have. An object the starter's holding names stays alive over the run,
  so no cleanup releases its state.
-/

@[expose] public section


namespace Kernel

/-- Two members that own one storage root are one above the other: the
activation or the object the root names has an origin both are prefixes of. -/
theorem OwnRoot.comparable {x y : StrandId} {r : Root} (hx : OwnRoot x r) (hy : OwnRoot y r) :
    x <+: y ∨ y <+: x := by
  have key : ∀ o : StrandId, x.isPrefixOf o = true → y.isPrefixOf o = true →
      x <+: y ∨ y <+: x := by
    intro o hx hy
    have px := List.isPrefixOf_iff_prefix.mp hx
    have py := List.isPrefixOf_iff_prefix.mp hy
    by_cases le : x.length ≤ y.length
    · exact .inl (Lineage.shorter px py le)
    · exact .inr (Lineage.shorter py px (by omega))
  rcases r with ⟨⟨o, i⟩, name⟩ | ⟨⟨o, i⟩⟩ | name | ⟨⟨o, i⟩⟩ | ⟨⟨o, i⟩⟩
  · exact key o hx hy
  · exact key o hx hy
  · simp [OwnRoot, ownRootB] at hx
  · exact key o hx hy
  · exact key o hx hy

namespace ChildRun

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {m n start after next : Machine P}
  {y : StrandId} {k : MemberKey} {st t : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- The machine invariants of part #1119 along every prefix of the run. -/
theorem preserves (facts : MemberFacts c env J V den T m) (openEnd : m.ended = none) :
    Lineage.Preserves c env m := by
  apply Lineage.preservesOfRows facts.faithful.stayLocal openEnd
  intro u v t turn mode pending run
  exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
    (Lineage.controls c env openEnd) mode pending run

/-- An entry's strand of the launch is new at it: no member of the machine
before the launch has that strand, whatever its key. The strand names the
origin and the count of the entry (`JoinLaunch.stack`), and each strand a
member names is below its origin's count of started children. -/
theorem newKey (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} : (z, key) ∉ b.before.members := by
  intro mem
  have steps := preserves ctx.facts ctx.ready.live
  obtain ⟨reach0, _, _, _, _, _, _, stepL, restL⟩ := ctx.ready.wait.launch
  have state := steps.state (show PassesThrough c env m b.before from
    ⟨reach0, .step _ _ _ (.strand b.starter.id) stepL restL⟩)
  have reserved := state.records z key mem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have hlt : j < b.entries.length := by
    rw [← ctx.launched.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, each⟩ := ctx.launched.stack
  obtain ⟨eq, _⟩ := each j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem hlt)
  have lt : (b.before.counts b.frame.origin).started + j <
      (b.before.counts b.frame.origin).started :=
    reserved b.frame.origin ((b.before.counts b.frame.origin).started + j)
      (by rw [eq]; exact List.prefix_refl _)
  omega

/-- The launch member a position of a child names. -/
theorem born {z : StrandId} {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) : (z, key) ∈ b.start.members := by
  obtain ⟨_, _, _, _, _, _, born, _⟩ := position.birth
  exact born

/-- The member of a child's position is a direct child of the launch. -/
theorem starts (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) : b.Starts z key :=
  JoinProtection.startsAt ctx.ready.wait (born position) (newKey ctx hz)

/-- `ChildSources.members`. -/
theorem members (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ x ∈ b.start.members, x ∈ u.members :=
  PlaceSource.soloMembers ctx.ready.wait.launch (starts ctx hz position) position.alone

/-- `ChildSources.targets`: `MemberSite.Contributions` at the actual copies
keeps every access of the child's run off the targets. -/
theorem targets (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a, ChildAccess b u a → ∀ cl : CellPart, cl.In b.cells →
      a.place.overlaps (b.starter.reached cl.cell) = false := by
  rintro a ⟨i, e, hi, he, ha, _⟩ cl hcl
  obtain ⟨_, copyStart, each⟩ :=
    (ctx.facts.sites b ctx.ready.wait.launch).2 z key (born position) (newKey ctx hz)
  obtain ⟨_, v, _, _, _, _, _, _, _, cover, _⟩ :=
    each b.start.store b.start.store copyStart copyStart u position.alone
  have mem : e ∈ u.trace.toList.drop b.start.trace.size := by
    refine List.mem_iff_getElem?.mpr ⟨i - b.start.trace.size, ?_⟩
    rw [List.getElem?_drop, show b.start.trace.size + (i - b.start.trace.size) = i by omega,
      Array.getElem?_toList]
    exact he
  have copy := (cover e mem a ha).1 cl hcl
  have h1 : (!a.place.overlaps (cl.cell.redirectBy b.starter.reach.redirect)) = true :=
    (Bool.and_eq_true_iff.mp copy).1
  simp only [Bool.not_eq_true'] at h1
  exact h1

/-- The actual launch is reached from the start. -/
theorem reachesStart (launch : b.Occurs c env m) : Reaches c env (Machine.start c) b.start :=
  Lineage.append launch.1 (.step _ _ _ (.strand b.starter.id) launch.2.2.2.2.2.2.2.1 (.refl _))

/-- Everything the child's run appends to the trace is an event of its own
strand under an origin the child is a prefix of. -/
theorem events (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∃ es, u.trace.toList = b.start.trace.toList ++ es ∧
      ∀ e ∈ es, e.strand = z ∧ z <+: e.origin := by
  have sound := ctx.facts.obligations _ _ _ position.birth
    (JoinSiblingsApart.provedAt ctx.facts.faithful.sites ctx.facts.permitted ctx.ready.wait.launch
      (starts ctx hz position))
  have reach := reachesStart ctx.ready.wait.launch
  exact PlaceSource.soloEvents ctx.ready.wait.launch (starts ctx hz position)
    (fun w path => ObjectPlaces.originAlong reach path.reaches z)
    (fun w path => (sound w path).2.1) position.alone

/-- `ChildSources.origin`: every event of the run after the launch has an
origin the child is a prefix of. -/
theorem origin (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ (i : Nat) (e : Event), b.start.trace.size ≤ i → u.trace[i]? = some e → z <+: e.origin := by
  intro i e hi he
  obtain ⟨es, tr, ok⟩ := events ctx hz position
  have ge : b.start.trace.toList.length ≤ i := by simpa using hi
  have there : u.trace.toList[i]? = some e := by
    rw [Array.getElem?_toList]
    exact he
  rw [tr, List.getElem?_append_right ge] at there
  exact (ok e (List.mem_of_getElem? there)).2

/-- The strand of an entry of the launch is the origin's next child, and its
member is listed at the launch. -/
theorem entry (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) :
    ∃ j, z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] ∧
      ∃ key : MemberKey, key.origin = b.frame.origin ∧
        key.site = (b.before.counts b.frame.origin).sites ∧ (z, key) ∈ b.start.members := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have hlt : j < b.entries.length := by
    rw [← ctx.launched.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, each⟩ := ctx.launched.stack
  obtain ⟨eq, _, mem, _⟩ := each j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem hlt)
  let key : MemberKey :=
    { origin := b.frame.origin, site := (b.before.counts b.frame.origin).sites, index := j,
      taken := true }
  exact ⟨j, eq, key, rfl, rfl, mem⟩

/-- `ChildSources.siblings`: the cover gives the child's own storage, which no
other entry of the launch owns since entries are equally deep origins, or
storage no member of the child's site owns. -/
theorem siblings (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a, ChildAccess b u a → OrdinaryRoot a.place.root →
      ∀ z' ∈ ids, z' ≠ z → ¬ OwnRoot z' a.place.root := by
  intro a access _ z' hz' ne own'
  have launch := starts ctx hz position
  obtain ⟨i, e, hi, he, ha, no⟩ := access
  have cover := JoinSiblingsApart.coverAt ctx.facts ctx.ready.wait.launch launch position.birth
    position.alone (members ctx hz position) he (origin ctx hz position i e hi he) ha no
  rcases cover with own | ⟨apart, _⟩
  · obtain ⟨j, ej, _⟩ := entry ctx hz
    obtain ⟨j', ej', _⟩ := entry ctx hz'
    have len : z.length = z'.length := by rw [ej, ej']; simp
    rcases own.comparable own' with h | h
    · exact ne (Lineage.equal h (by omega)).symm
    · exact ne (Lineage.equal h (by omega))
  · obtain ⟨j', ej', key', ko, ks, mem'⟩ := entry ctx hz'
    exact apart z' key' (members ctx hz position _ mem')
      (ko.trans launch.1.symm) (ks.trans (by rw [launch.2.1, launch.1])) own'

/-- The walk of the child's run, with the child's record at the launch: its
reach holds what the starter's holds, its redirects put the site's cells to
its copies ahead of the starter's, and they send nothing to a place outside
copies. -/
theorem walkOf (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∃ ch : Strand P, ch.reach.holding = b.starter.reach.holding ∧
      (∃ A : List (CellPlaces × Place), ch.reach.redirect = A ++ b.starter.reach.redirect ∧
        (∀ e ∈ A, ∃ i, e.2 = copyPlace (z, 0) i) ∧
        ∀ cl ∈ b.cells, ∃ i, (cl.places, copyPlace (z, 0) i) ∈ A) ∧
      Ordinary.CopyNames ch.reach ∧
      ChildWalk.Walk z ch.reach b.start b.start.trace.size u := by
  have live : m.ended = none := ctx.ready.live
  have launch := starts ctx hz position
  obtain ⟨_, proved, _, _⟩ := Launch.fromBirth ctx.facts position.birth live position.alone
  have hr : ∀ x, IsContext (ChildLocal.below z m) x → IsContext m x :=
    fun x h => (ChildLocal.isContext_below.mp h).1
  have nz : ∀ x, IsContext (ChildLocal.below z m) x → ¬ z <+: x :=
    fun x h => (ChildLocal.isContext_below.mp h).2
  obtain ⟨before, s, reached, step, suffix, _, _, _⟩ := position.birth
  have pre : Reaches c env (Machine.start c) b.start :=
    reached.tail (show stepAt c env before (.strand s) = some b.start from step)
  obtain ⟨st0, c0⟩ := ChildLocal.launchState ctx.facts live (ChildLocal.below z m) hr pre suffix
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have jlt : j < b.entries.length := by
    rw [← ctx.launched.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have he : b.entries[j]? = some b.entries[j] := List.getElem?_eq_getElem jlt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, info⟩ := ctx.launched.stack
  obtain ⟨_, _, _, _, _, _, _, _, ⟨ch, hch, _⟩, _⟩ :=
    info j z b.entries[j].1 b.entries[j].2 hj he
  obtain ⟨chMode, chPending, chMember, chDone, chHolding, chWithin, A, chRedirect, copies, keys⟩ :=
    Launch.childRecord ctx.ready.wait ctx.paused hz hch
  have chMem : ch ∈ b.start.strands := List.mem_of_find?_eq_some hch
  have inv0 : ChildLocal.Inv (ChildLocal.below z m) z b.start b.start := by
    refine ⟨st0, fun x hx => Or.inl hx, ?_, ⟨[], by simp, by simp⟩⟩
    intro x hx hid
    have same : x = ch := st0.index.unique hx chMem (hid.trans (Ordinary.idOf hch).symm)
    rw [same]
    exact chMode
  have states : ∀ x, StepsAlone c env.solo z (fun _ => True) b.start x →
      Ordinary.State (ChildLocal.below z m) x :=
    fun x path => (ChildLocal.walk ctx.facts position.birth proved ⟨nz, c0⟩ (StepsAlone.refl _)
      path (ReplaySides.soloFacts ctx.facts position.birth live path).live inv0).state
  have holding : ch.reach.holding = b.starter.reach.holding := by
    simp [Strand.reach, chHolding, chWithin]
  have redirect : ch.reach.redirect = A ++ b.starter.reach.redirect := by
    simp [Strand.reach, chHolding, chRedirect]
  have names : Ordinary.CopyNames ch.reach := fun e mem => ((st0.strands ch chMem).copies e mem).2
  have held := HeldLive.All.passed ctx.facts.faithful.counted ⟨pre, suffix⟩
  have walk := ChildWalk.runWalk (r := ch.reach) ctx.facts ctx.ready.wait.launch launch live states
    (fun t found => by
      rw [hch] at found
      cases found
      exact ⟨rfl, chMember, chPending⟩)
    held (ChildWalk.liveAt st0 held chMem chDone) position.alone
  exact ⟨ch, holding, ⟨A, redirect, copies, keys⟩, names, walk⟩

/-- `ChildSources.own`: an access at a place the child's redirects give is
to one of its copies or to a place the starter's redirects give; a creation
writes the root of an object of the child's subtree. -/
theorem own (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a, ChildAccess b u a → OrdinaryRoot a.place.root →
      OwnRoot z a.place.root ∨ ∃ p, a.place = b.starter.reached p := by
  rintro a ⟨i, e, hi, he, ha, rel⟩ _
  obtain ⟨ch, _, ⟨A, redirect, copies, _⟩, _, walk⟩ := walkOf ctx hz position
  rcases ChildWalk.access walk hi he ha rel with ⟨⟨q, place⟩, _⟩ | ⟨kind, o, place, mine, _⟩
  · rw [place, redirect]
    exact ChildWalk.ownOf copies q
  · left
    rw [place]
    exact ChildWalk.ownCreated kind mine

/-- `ChildSources.held`: the reach the run accesses object state under holds
what the starter's holds; a creation's state is of an object of the child's
subtree that the launch does not have. -/
theorem held (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a, ChildAccess b u a → ∀ o, a.place.root = .state o →
      o ∈ b.starter.reach.holding ∨ (z <+: o.1 ∧ b.start.obj? o = none) := by
  rintro a ⟨i, e, hi, he, ha, rel⟩ o root
  obtain ⟨ch, holding, _, _, walk⟩ := walkOf ctx hz position
  rcases ChildWalk.access walk hi he ha rel with ⟨_, inHolding⟩ | ⟨kind, o', place, mine, absent⟩
  · left
    rw [← holding]
    exact inHolding o root
  · right
    rw [place] at root
    have same : o' = o := ChildEvents.root_obj_eq (r := kind.root o') (ChildWalk.kind_root kind o') (.inl root)
    subst same
    exact ⟨mine, absent⟩

/-- `ChildSources.kept`: an object the starter's holding names stays alive
over the run, so no cleanup releases its state; an object a cleanup releases
that the launch does not have was created in the child's subtree. -/
theorem kept (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → u.trace[i]? = some e →
      e.kind = .access a → u.objectReleaseAt i = true → ∀ o, a.place.root = .state o →
        o ∉ b.starter.reach.holding ∧ (b.start.obj? o = none → z <+: o.1) := by
  intro i e a _ he ha rel o root
  obtain ⟨ch, holding, _, _, walk⟩ := walkOf ctx hz position
  refine ⟨fun inHolding => ?_, fun absent => ?_⟩
  · have alive := walk.live o (by rw [holding]; exact inHolding)
    have no := Ordinary.notCleanup he ha (by rw [root]; trivial)
      (fun o' h => by
        rw [root] at h
        cases h
        exact alive)
    rw [rel] at no
    cases no
  · rcases ChildWalk.bornInside (reachesStart ctx.ready.wait.launch) position.alone
        (ChildWalk.released_present he ha root rel) with old | mine
    · exact absurd absent old
    · exact mine

/-- `ChildSources.cells`: the child's redirects send every place under a
cell to the cell's copy, and no redirect sends a place under a cell, whose
name is outside the copies. -/
theorem cells (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a, ChildAccess b u a → OrdinaryRoot a.place.root → ¬ OwnRoot z a.place.root →
      ∀ cl ∈ b.cells, cl.places.covers a.place ≠ true := by
  rintro a ⟨i, e, hi, he, ha, rel⟩ _ notOwn cl hcl
  obtain ⟨ch, _, ⟨A, redirect, _, keys⟩, names, walk⟩ := walkOf ctx hz position
  rcases ChildWalk.access walk hi he ha rel with ⟨⟨q, place⟩, _⟩ | ⟨kind, o, place, mine, _⟩
  · obtain ⟨j, key⟩ := keys cl hcl
    have mem : (cl.places, copyPlace (z, 0) j) ∈ ch.reach.redirect := by
      rw [redirect]
      exact List.mem_append_left _ key
    rw [place]
    exact Ordinary.redirectedAway mem
      (Ordinary.originalCell ctx.facts.faithful.names ctx.ready.wait.launch cl hcl) names
  · exact (notOwn (by rw [place]; exact ChildWalk.ownCreated kind mine)).elim

end ChildRun

/-- #1595, #1644. Where a child's accesses lie over its whole isolated run
from the actual launch. -/
theorem memberChildSources : MemberChildSources := by
  intro C P Q _ c env J V den T m y k st b ids n start after next t ctx z hz child key u position
  exact ⟨ChildRun.members ctx hz position, ChildRun.own ctx hz position,
    ChildRun.held ctx hz position, ChildRun.kept ctx hz position,
    ChildRun.targets ctx hz position, ChildRun.siblings ctx hz position,
    ChildRun.origin ctx hz position, ChildRun.cells ctx hz position⟩

end Kernel
