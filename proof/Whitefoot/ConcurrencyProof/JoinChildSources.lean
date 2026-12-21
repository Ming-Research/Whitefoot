import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.JoinAvailable

/-! # Where a child's accesses lie over its isolated run (#1595)

The shared statement is `MemberChildSources` in `ConcurrencyLemmas.lean`, a
premise of `memberJoinInputs_of` in `JoinInputs.lean`. It is still open. This
file proves these of its fields:

* `newKey`, `starts`: an entry's strand of the launch is new at it, so the
  member `MemberPosition` names is the launch's own (`MemberSite.Starts`),
  which `ObligationsSound`, `MemberSite.Contributions` and the solo
  invariants all take;
* `members`: the run keeps the members the launch lists (`ChildSources.members`);
* `targets`: no access of the run overlaps a target (`ChildSources.targets`);
* `events`, `origin`: every event the run appends is of the child's strand
  under an origin the child is a prefix of (`ChildSources.origin`);
* `covered`, `coverAt`: `ObligationsSound`'s conclusion at the run's last
  machine then applies to each access of the run that is not an object's
  cleanup, and so does the cover by the rows' views of each taken member of
  the launch below the child. These are lemmas, not fields: `origin` gives them
  (`JoinSiblingsApart.coverAt` is the same step for the child's own key);
* `siblings`: the cover gives each access either storage the child owns,
  which no other entry of the launch owns, or storage no member of the same
  site owns (`ChildSources.siblings`).

Not proved here: `own`, `held`, `kept` and `cells`. Each needs facts about the rows the
run executed, where it stood in its holding and its redirects, and the
locality of the references it held, which no invariant of #1119 or #1120 gives
of a run alone (`Lineage.State` and `Lineage.Preserves` are stated of actual
runs, and `PlaceSource.Inv` keeps no reaches).
-/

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
  {den : Denotes Q} {T : Place → Owned → Prop} {m n start after next : Machine P}
  {y : StrandId} {k : MemberKey} {st t : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- The machine invariants of part #1119 along every prefix of the run. -/
private theorem preserves (facts : MemberFacts c env J V den T m) (openEnd : m.ended = none) :
    Lineage.Preserves c env m := by
  apply Lineage.preservesOfRows facts.faithful.stayLocal openEnd
  intro u v t turn mode pending run
  exact turn.row facts (Lineage.controls c env openEnd) mode pending run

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
    ∀ a, ChildAccess b u a → ∀ cl ∈ b.cells,
      a.place.overlaps (b.starter.reached cl.cell) = false := by
  rintro a ⟨i, e, hi, he, ha, _⟩ cl hcl
  obtain ⟨_, copyStart, each⟩ :=
    (ctx.facts.sites b ctx.ready.wait.launch).2 z key (born position) (newKey ctx hz)
  obtain ⟨_, v, _, _, _, _, _, _, _, cover, _⟩ :=
    each b.start.store b.start.store copyStart copyStart u position.alone
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hcl
  have mem : e ∈ u.trace.toList.drop b.start.trace.size := by
    refine List.mem_iff_getElem?.mpr ⟨i - b.start.trace.size, ?_⟩
    rw [List.getElem?_drop, show b.start.trace.size + (i - b.start.trace.size) = i by omega,
      Array.getElem?_toList]
    exact he
  have copy := cover e mem a ha j cl hj
  have h1 : (!a.place.overlaps (cl.cell.redirectBy b.starter.reach.redirect)) = true :=
    (Bool.and_eq_true_iff.mp copy).1
  simp only [Bool.not_eq_true'] at h1
  exact h1

/-- The actual launch is reached from the start. -/
theorem reachesStart (launch : b.Occurs c env m) : Reaches c env (Machine.start c) b.start :=
  Lineage.append launch.1 (.step _ _ _ (.strand b.starter.id) launch.2.2.2.2.2.2.2.1 (.refl _))

/-- The child's view passed its obligations, since its site's view is unbarred
at the entry's index (`MemberSite.unbarred`). -/
theorem proved (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    J.obligations ((V key.origin key.site).member key.index) = .proved := by
  have starts := starts ctx hz position
  have unbarred := MemberSite.unbarred ctx.ready.wait.launch ctx.facts.faithful.sites
    ctx.facts.permitted starts.2.2.2.1
  rw [starts.2.1, starts.1]
  cases h : J.obligations ((V b.frame.origin (b.before.counts b.frame.origin).sites).member
      key.index) <;> first | rfl | simp [Member.barred, h] at unbarred

/-- Everything the child's run appends to the trace is an event of its own
strand under an origin the child is a prefix of. -/
theorem events (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∃ es, u.trace.toList = b.start.trace.toList ++ es ∧
      ∀ e ∈ es, e.strand = z ∧ z <+: e.origin := by
  have sound := ctx.facts.obligations _ _ _ position.birth (proved ctx hz position)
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

/-- Each access of the run that is not an object's cleanup is a program
access of an origin the child is a prefix of, which `ObligationsSound`
covers. -/
theorem covered (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a, ChildAccess b u a → EnclosingCover V den u z a := by
  rintro a ⟨i, e, hi, he, ha, no⟩
  have sound := ctx.facts.obligations _ _ _ position.birth (proved ctx hz position)
  exact (sound u position.alone).2.2.2 i e a he (origin ctx hz position i e hi he) ha no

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
  have cover := covered ctx hz position a access z key
    (members ctx hz position _ (born position)) launch.2.2.1 (List.prefix_refl z)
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

/-- The cover by the rows' views of the starter's and its ancestors' members:
`EnclosingCover` (`covered`) speaks of every taken member of the run that lies
below the child, and `members` keeps every member of the launch, so each
taken member of the launch below the child covers the access (#1597). -/
theorem coverAt {z : StrandId} {u : Machine P} {a : Access}
    (cover : EnclosingCover V den u z a) (kept : ∀ x ∈ b.start.members, x ∈ u.members)
    {x : StrandId} {key : MemberKey} (mem : (x, key) ∈ b.start.members)
    (taken : key.taken = true) (below : x <+: z) : AccessCovered V den u x key a :=
  cover x key (kept _ mem) taken below

end ChildRun
end Kernel
