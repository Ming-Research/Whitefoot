import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.MemberBirths
import Whitefoot.ConcurrencyProof.MemberLineage
import Whitefoot.ConcurrencyProof.MemberObjects
import Whitefoot.ConcurrencyProof.MemberPlaceSources
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.ConcurrencyProof.ReplayAccess

/-! # What a member has from its starter

The premises on views, places and handles hold at every earlier machine of an
execution too (`Given.restrict`). A member that starts finds no handle of a
shared object among what its launch binds (`Given.freshFree`): the value came
from a place that a write of the member's view covers, and `writesHandle` bars
such a member. A strand below an unfinished member is itself a member, and
each place it reaches is one the member reaches or a copy below the member
(`climbed`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for `OutsideHandles.lean`.
-/

namespace Kernel
namespace StarterPlaces

open OwnedCleanup (recorded_passed kind_of_some kind_unique)
open RootChanges (KindIs)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {last m n u v : Machine P} {src : StepSource} {y z s : StrandId} {k : MemberKey}

/-- The premises at one machine, for one pair of views and places. -/
structure Given (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop) (m : Machine P) : Prop where
  facts : MemberFacts c env J V den T m
  tells : ViewsTellHandles c env J V den m
  launch : LaunchValuesCovered c env J V den m
  made : HandlesNotMade c env m
  lists : CreationsListHandles c env m

theorem taken_longer (path : Reaches c env u m) (h : StepTaken c env u n s) : StepTaken c env m n s := by
  obtain ⟨reach, w, step, rest⟩ := h
  exact ⟨reach, w, step, Lineage.append rest path⟩

theorem Given.restrict (g : Given c env J V den T m) (path : PassesThrough c env m u) :
    Given c env J V den T u where
  facts := memberFactsRestrict C P Q c env J V den T m g.facts u path
  tells := fun m₀ m₁ s y k i e a reach step rest =>
    g.tells m₀ m₁ s y k i e a reach step (Lineage.append rest path.2)
  launch := fun m₀ st f callers s' evs members cells next i entry arg taken =>
    g.launch m₀ st f callers s' evs members cells next i entry arg (taken_longer path.2 taken)
  made :=
    { rows := fun m₀ st f callers s' evs ctl taken =>
        g.made.rows m₀ st f callers s' evs ctl (taken_longer path.2 taken)
      produced := fun m₀ m₁ st k dest writes next reach step rest =>
        g.made.produced m₀ m₁ st k dest writes next reach step (Lineage.append rest path.2)
      joined := fun m₀ st ids cells next taken =>
        g.made.joined m₀ st ids cells next (taken_longer path.2 taken) }
  lists := fun m₀ st f callers s' evs kind walk v dest next taken =>
    g.lists m₀ st f callers s' evs kind walk v dest next (taken_longer path.2 taken)

theorem Given.steps (g : Given c env J V den T m) (openEnd : m.ended = none) : Lineage.Preserves c env m := by
  apply Lineage.preservesOfRows g.facts.faithful.stayLocal openEnd
  intro u v t turn mode pending run
  exact turn.row g.facts.faithful.stayLocal g.facts.faithful.sites g.facts.permitted
    (Lineage.controls c env openEnd) mode pending run

theorem shared_iff {h : Held} : m.holdsShared h = true ↔ ∃ o ∈ h.handleList, KindIs m o .shared := by
  unfold Machine.holdsShared
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, has, test⟩
    refine ⟨o, has, ?_⟩
    cases look : m.obj? o with
    | none => simp [look] at test
    | some b => exact ⟨b, look, by simpa [look] using test⟩
  · rintro ⟨o, has, b, look, kind⟩
    exact ⟨o, has, by simp [look, kind]⟩

/-! ## What a launch binds -/

theorem bind_root (t : Store) (act : ActId) (args : List (String × Held)) {r : Root} {h : Held}
    (found : (bindArgs t act args).root? r = some h) :
    t.root? r = some h ∨ (∃ name, r = .binding act name) ∧ ∃ a ∈ args, a.2 = h := by
  have base : ∀ b : Store,
      (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) b).root? r = some h →
      b.root? r = some h ∨ (∃ name, r = .binding act name) ∧ ∃ a ∈ args, a.2 = h := by
    clear found
    induction args with
    | nil => exact fun _ found => .inl found
    | cons x xs ih =>
      obtain ⟨name, w⟩ := x
      intro b found
      rw [List.foldl_cons] at found
      rcases ih _ found with old | ⟨at_, a, ha, eq⟩
      · have old : (b.setRoot (.binding act name) (some w)).root? r = some h := old
        by_cases same : r = .binding act name
        · subst same
          rw [Store.root?_setRoot_self] at old
          exact .inr ⟨⟨_, rfl⟩, (name, w), List.mem_cons_self, Option.some.inj old⟩
        · rw [Store.root?_setRoot_other _ _ same] at old
          exact .inl old
      · exact .inr ⟨at_, a, List.mem_cons_of_mem _ ha, eq⟩
  exact base (t.beginActivation act) found

/-- A root of the store after a launch had its value before, or is a binding
of a member's first activation, given an argument of the member or the initial
copy of a cell. -/
theorem member_root (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat) {q : Root} {h : Held},
      (startMembers m s o site cells r k entries).1.store.root? q = some h →
      m.store.root? q = some h ∨ ∃ i entry, entries[i]? = some entry ∧
        (∃ name, q = .binding (o ++ [(m.counts o).started + i], 0) name) ∧
        ((∃ a ∈ entry.2, a.2 = h) ∨ ∃ cl ∈ cells, cl.family.initialCopy = some h)
  | [], _, _, _, _, found => .inl found
  | (entry, args) :: rest, m, k, q, h, found => by
    rw [startMembers_cons] at found
    rcases member_root s o site cells r rest _ (k + 1) found with old | ⟨i, e, at_, ⟨name, eq⟩, why⟩
    · have same : (startNext m s o site cells r k entry args).store =
          (startBase m s o site cells r k entry args).store := Machine.emit_store _ _ _
      rw [same] at old
      rcases bind_root m.store (o ++ [(m.counts o).started], 0) _ old with was | ⟨⟨name, eq⟩, a, ha, eqh⟩
      · exact .inl was
      · refine .inr ⟨0, (entry, args), rfl, ⟨name, eq⟩, ?_⟩
        rcases List.mem_append.mp ha with arg | init
        · exact .inl ⟨a, arg, eqh⟩
        · obtain ⟨⟨j, cl⟩, hj, eqj⟩ := List.mem_filterMap.mp init
          refine .inr ⟨cl, (List.of_mem_zip hj).2, ?_⟩
          have eqj : cl.family.initialCopy.map (fun h => (copyName j, h)) = some a := eqj
          obtain ⟨w, copy, pair⟩ := Option.map_eq_some_iff.mp eqj
          rw [copy, ← eqh, ← pair]
    · refine .inr ⟨i + 1, e, at_, ⟨name, ?_⟩, why⟩
      rw [eq, StrandOrigins.startNext_counts, Nat.add_assoc, Nat.add_comm 1 i]

/-- A binding after a launch is of an activation there was before, or is what
the launch binds for one of its members. -/
theorem launch_binding {b : MemberSite P} (occurs : b.Occurs c env last) {act : ActId} {name : String} {h : Held}
    (found : b.start.store.root? (.binding act name) = some h) :
    Lineage.Reserved b.before act.1 ∨ ∃ i entry, b.entries[i]? = some entry ∧
      act = (b.frame.origin ++ [(b.before.counts b.frame.origin).started + i], 0) ∧
      ((∃ a ∈ entry.2, a.2 = h) ∨ ∃ cl ∈ b.cells, cl.family.initialCopy = some h) := by
  obtain ⟨base, store, _, count, _, _, data⟩ := JoinProtection.launchStep occurs
  obtain ⟨reach, _, _, _, _, ⟨evs, row⟩, _⟩ := occurs
  rw [data.1] at found
  rcases member_root _ _ _ _ _ b.entries base 0 found with old | ⟨i, entry, at_, ⟨name', eq⟩, why⟩
  · rw [store] at old
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    have frame := FrameStep.execRow_frame _ _ _ _ _ _ row inv.bound
    have mem := frame.1 act name (by rw [old]; rfl)
    rw [frame.2.1] at mem
    exact .inl (inv.acts _ mem).2
  · rw [count] at eq
    injection eq with eqa _
    exact .inr ⟨i, entry, at_, eqa, why⟩

/-- A member whose view writes a place that holds a handle has no permission. -/
theorem barred_of {mem : Member Q} {a : FootAccess Q} (listed : a ∈ mem.accesses) (own : a.own = false)
    (writes : a.use.writes = true) (defines : a.defines = false) (holds : J.holdsHandle a.place = true) :
    mem.barred J = true := by
  have yes : J.writesHandle mem = true :=
    List.any_eq_true.mpr ⟨a, listed, by simp [own, writes, defines, holds]⟩
  simp [Member.barred, yes]

/-- What a launch binds for a member holds no handle of a shared object. -/
theorem Given.launched (g : Given c env J V den T last) {b : MemberSite P} (occurs : b.Occurs c env last)
    (starts : b.Starts z k) {name : String} {h : Held}
    (found : b.start.store.root? (.binding (z, 0) name) = some h) : b.start.holdsShared h = false := by
  have launch := occurs
  obtain ⟨reach, look, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, taken, step, rest⟩ := launch
  have mem := List.mem_of_find?_eq_some look
  have turn : StepTaken c env last b.before b.starter.id := ⟨reach, b.start, step, rest⟩
  obtain ⟨counts, _, plain⟩ := g.made.rows b.before b.starter b.frame fs b.store evs _ turn mem mode pending
    frames row
  obtain ⟨org, _, _, lt, eqz, _⟩ := starts
  rcases launch_binding occurs found with used | ⟨i, entry, at_, eq, why⟩
  · have less := used k.origin ((b.before.counts k.origin).started + k.index) (by
      rw [← eqz]
      exact Lineage.self z)
    omega
  · have same : i = k.index := by
      have e : z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + i] := congrArg Prod.fst eq
      rw [eqz, org] at e
      have := (Lineage.sameEdge e).2
      omega
    refine Bool.eq_false_iff.mpr fun yes => ?_
    obtain ⟨o, has, kind⟩ := shared_iff.mp yes
    rcases why with ⟨arg, harg, rfl⟩ | ⟨cl, hcl, copy⟩
    · have carried : o ∈ (Control.overlap b.entries b.cells b.next).handles := by
        unfold Control.handles
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨arg.2, List.mem_flatMap.mpr
          ⟨entry, List.mem_of_getElem? at_, List.mem_map.mpr ⟨arg, harg, rfl⟩⟩, has⟩)
      have stored : o ∈ storeHandles b.before.store := by
        have le := counts o
        rw [List.count_append] at le
        have pos := List.count_pos_iff.mpr carried
        exact List.count_pos_iff.mp (by omega)
      have here := (recorded_passed g.made b.before
        ⟨reach, .step _ _ _ (.strand b.starter.id) step rest⟩).store.held o stored
      obtain ⟨k', was⟩ := kind_of_some here
      have eqk := kind_unique kind (MemberObjects.kinds_step (src := .strand b.starter.id) reach step was)
      rw [← eqk] at was
      obtain ⟨a, _, _, _, w, hw, ⟨own, writes, _⟩, defines, holds⟩ := g.launch b.before b.starter b.frame fs
        b.store evs b.entries b.cells b.next i entry arg turn mem mode pending frames row taken at_ harg
        (shared_iff.mpr ⟨o, has, was⟩)
      have free := MemberSite.unbarred occurs g.facts.faithful.sites g.facts.permitted (i := i)
        (by rw [same]; exact lt)
      rw [barred_of hw own writes defines holds] at free
      cases free
    · have none_ := plain cl hcl
      cases family : cl.family with
      | op identity combine =>
        rw [family] at copy none_
        have copy : some (Held.owned identity) = some h := copy
        cases copy
        have has : o ∈ identity.handles := has
        have free : identity.handles = [] := none_.1
        rw [free] at has
        cases has
      | mark constant =>
        rw [family] at copy
        cases copy

/-- A member starts with no handle of a shared object in its bindings. -/
theorem Given.freshFree (g : Given c env J V den T last) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (rest : Reaches c env v last) (here : (y, k) ∈ v.members)
    (new : (y, k) ∉ u.members) (taken : k.taken = true) {name : String} {h : Held}
    (found : v.store.root? (.binding (y, 0) name) = some h) : v.holdsShared h = false := by
  cases src with
  | strand s =>
    obtain ⟨_, b, occurs, _, _, _, before, start⟩ :=
      (Launch.progress (Launch.reachedValid reach) step).birth y k here new taken last reach rest
    subst before
    subst start
    exact g.launched occurs (JoinProtection.startsOf occurs here new) found
  | host s => exact absurd (Birth.host_members step ▸ here) new
  | terminate => exact absurd (Birth.terminate_members step ▸ here) new

/-! ## Below an unfinished member -/

/-- A strand that runs at an origin below a member is below it. -/
theorem under (state : Lineage.State c env last u) {t : Strand P} (present : Lineage.Present u y)
    (look : u.strand? s = some t) (pre : y <+: u.originOf s) : y <+: t.id := by
  rw [ChildWrites.found_origin look] at pre
  exact (state.get look).owner.longest y present pre

theorem redirect_append (cs rs : List (Place × Place)) (p : Place) :
    p.redirectBy (cs ++ rs) = p.redirectBy rs ∨ ∃ d ∈ cs, (p.redirectBy (cs ++ rs)).root = d.2.root := by
  unfold Place.redirectBy
  rw [List.find?_append]
  cases found : cs.find? (fun (c, _) => c.covers p) with
  | none => exact .inl rfl
  | some d =>
    obtain ⟨cell, copy⟩ := d
    exact .inr ⟨_, List.mem_of_find?_eq_some found, rfl⟩

/-- A strand below an unfinished member is a member, and reaches what that
member reaches or a copy that is a binding below it. -/
theorem climbed (state : Lineage.State c env last u) (tk : Lineage.Taken u y k) {t : Strand P}
    (look : u.strand? t.id = some t) (live : t.completed = false) (pre : y <+: t.id) :
    t.member = true ∧ ∃ s, u.strand? y = some s ∧ s.completed = false ∧ t.reach.holding = s.reach.holding ∧
      ∀ p, t.reached p = s.reached p ∨ OwnRoot y (t.reached p).root := by
  obtain ⟨child, hc, member⟩ := state.taken _ _ tk
  revert pre
  refine state.climb (fun v => y <+: v.id → v.member = true ∧ ∃ s, u.strand? y = some s ∧
    s.completed = false ∧ v.reach.holding = s.reach.holding ∧
      ∀ p, v.reached p = s.reached p ∨ OwnRoot y (v.reached p).root)
    ?_ ?_ t look live
  · intro v hv _ ctx sub
    obtain ⟨w, hw, no⟩ := state.contexts v hv ctx y ⟨_, hc⟩ sub
    cases Option.some.inj (hc.symm.trans hw)
    rw [member] at no
    cases no
  · intro v hv unfinished isMember b parent ids _ _ wait ih sub
    refine ⟨isMember, ?_⟩
    have ok := state.get wait.lookup
    rcases (wait.edge ok).parent ok.owner ⟨_, hc⟩ sub with above | eq
    · obtain ⟨_, s, hs, active, holds, reaches⟩ := ih above
      refine ⟨s, hs, active, wait.holding.trans holds, fun p => ?_⟩
      have at_ : v.reached p = p.redirectBy (((List.range b.cells.length).zip b.cells).map (fun (i, cl) =>
          (cl.cell, copyPlace (v.id, 0) i)) ++ parent.reach.redirect) := by
        unfold Strand.reached
        rw [Lineage.reachRedirect v, wait.exact]
      rw [at_]
      rcases redirect_append (((List.range b.cells.length).zip b.cells).map (fun (i, cl) =>
          (cl.cell, copyPlace (v.id, 0) i))) parent.reach.redirect p with same | ⟨d, hd, root⟩
      · rw [same]
        exact reaches p
      · right
        obtain ⟨⟨i, cl⟩, _, rfl⟩ := List.mem_map.mp hd
        rw [root]
        exact List.isPrefixOf_iff_prefix.mpr sub
    · exact ⟨v, by rw [eq]; exact hv, unfinished, rfl, fun _ => .inl rfl⟩

/-! ## The events of a step -/

theorem event_index {e : Event} (h : e ∈ stepEvents u v) :
    ∃ i : Nat, u.trace.size ≤ i ∧ v.trace[i]? = some e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  unfold stepEvents at hj
  rw [List.getElem?_drop, Array.getElem?_toList] at hj
  exact ⟨u.trace.size + j, Nat.le_add_right _ _, hj⟩

theorem event_mem {i : Nat} {e : Event} (le : u.trace.size ≤ i) (h : v.trace[i]? = some e) :
    e ∈ stepEvents u v := by
  refine List.mem_iff_getElem?.mpr ⟨i - u.trace.size, ?_⟩
  unfold stepEvents
  rw [List.getElem?_drop, Array.getElem?_toList, show u.trace.size + (i - u.trace.size) = i by omega]
  exact h

/-- Each access of the row a step runs is an event of the step. -/
theorem row_event {x : Strand P} {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent}
    {ctl : Control P} (reach : Reaches c env (Machine.start c) u) (step : stepBy c env u x.id = some v)
    (look : u.strand? x.id = some x) (active : x.completed = false) (mode : x.mode = .run)
    (pending : x.pending = []) (frames : x.frames = f :: fs)
    (row : execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, ∃ (i : Nat) (e : Event),
      u.trace.size ≤ i ∧ v.trace[i]? = some e ∧ e.kind = .access a := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  obtain ⟨m₂, eff, run, eq⟩ := ReplaySteps.rowNextOf step look pending mode frames row
  have rel : FrameStep.Rel x.id u (ReplaySteps.rowMachine u x.id store evs) :=
    FrameStep.Rel.row (FrameStep.Rel.refl inv) row
  have lookM : (ReplaySteps.rowMachine u x.id store evs).strand? x.id = some x :=
    (ReplayControl.strand?_congr (ReplaySteps.rowMachine_strands u x.id store evs) x.id).trans look
  have originM : (ReplaySteps.rowMachine u x.id store evs).originOf x.id = f.origin := by
    rw [ChildWrites.found_origin lookM]
    unfold Strand.origin
    rw [frames]
  have grown := (FrameStep.frameWalk c env x.id).controls (FrameStep.Rel.refl rel.now) lookM frames run rfl
    pending rfl originM rfl mode rfl (fun _ hall => own_execRow_finishes _ hall row) active pending mode
  exact ReplayAccess.rowSeen inv.record (by rw [eq]; exact grown.trace)

end StarterPlaces
end Kernel
