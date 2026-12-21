import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.JoinAvailable

/-! # Where a child's accesses lie over its isolated run (#1595)

The shared statement is `MemberChildSources` in `ConcurrencyLemmas.lean`, a
premise of `memberJoinInputs_of` in `JoinInputs.lean`. It is still open. This
file proves what the child's isolated run gives of the sources and the
targets without a walk over its events:

* `newKey`, `starts`: an entry's strand of the launch is new at it, so the
  member `MemberPosition` names is the launch's own (`MemberSite.Starts`),
  which `ObligationsSound`, `MemberSite.Contributions` and the solo
  invariants all take;
* `members`: the run keeps the members the launch lists (`ChildSources.members`);
* `targets`: no access of the run overlaps a target (`ChildSources.targets`).

Not proved here: `own`, `held`, `kept`, `siblings` and `covered`. Each needs
a walk over the events of the run alone, which no existing invariant gives
(`Lineage.State` and `Lineage.Preserves` are stated of actual runs, and
`PlaceSource.Inv` keeps no origins or reaches). `covered` is
`ObligationsSound`'s conclusion at the run's last machine for the access
events whose origin has the child as a prefix; the walk has to give that
origin for every access after the launch. `coverAt` then gives the cover by the
rows' views of each taken member of the launch below the child.
-/

namespace Kernel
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

/-- The cover by the rows' views of the starter's and its ancestors' members:
`ChildSources.covered` speaks of every taken member of the run that lies
below the child, and `members` keeps every member of the launch, so each
taken member of the launch below the child covers the access (#1597). -/
theorem coverAt {z : StrandId} {u : Machine P} {a : Access}
    (cover : EnclosingCover V den u z a) (kept : ∀ x ∈ b.start.members, x ∈ u.members)
    {x : StrandId} {key : MemberKey} (mem : (x, key) ∈ b.start.members)
    (taken : key.taken = true) (below : x <+: z) : AccessCovered V den u x key a :=
  cover x key (kept _ mem) taken below

end ChildRun
end Kernel
