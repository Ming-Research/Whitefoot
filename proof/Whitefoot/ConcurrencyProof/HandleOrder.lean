import Whitefoot.ConcurrencyProof.Invariants
import Whitefoot.ConcurrencyProof.MemberBirths
import Whitefoot.ConcurrencyProof.MemberLineage
import Whitefoot.ConcurrencyProof.StrandOrigins
import Whitefoot.RaceByEvents

/-!
# The orders on handles, frozen values and words (#1931)

Proves `HandlesOrdered` and `FrozenWordsOrdered`, each as `x_of (h₁ : S₁) … :
X` with `X` left open in `theorems.txt` until its premises are proved.
`RaceFree.lean` names the premises each may take.

`HoldersKeepOrder` puts an event before a witness: an event that is settled for
a place, or seen at it, is or happens before a use of a step that accessed the
place. The two lemmas here take the event on from the witness to a later
access. Whoever reads a place comes after what is settled for it
(`settled_then`), and whoever writes or consumes it comes after what is seen
at it (`seen_then`).
-/

namespace Kernel
namespace HandleOrder

open Lineage (Present Reserved Growth chain foundId lookupSelf)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' m₀ m₁ n u : Machine P} {src : StepSource} {i j k l : Nat} {d e e' : Event} {a a' : Access}
  {p q : Place} {o : ObjId}

/-! ## Events and orders -/

theorem inside {t : Array Event} (h : t[i]? = some e) : i < t.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem mem_trace {t : Array Event} (h : t[i]? = some e) : e ∈ t.toList := by
  rw [← Array.getElem?_toList] at h
  exact List.mem_of_getElem? h

theorem before_trans {t : Array Event} (h : HappensBefore t i j) (g : HappensBefore t j k) :
    HappensBefore t i k := (happensBeforeStrict t i j k).2 h g

/-- An event that is or happens before another happens before what that one
does. -/
theorem _root_.Kernel.AtOrBefore.to {t : Array Event} (h : AtOrBefore t i k) (g : HappensBefore t k j) :
    HappensBefore t i j := by
  rcases h with rfl | h
  · exact g
  · exact before_trans h g

theorem before_strand {t : Array Event} (hi : t[i]? = some e) (hj : t[j]? = some e') (lt : i < j)
    (same : e.strand = e'.strand) : HappensBefore t i j :=
  (hb_iff_transGen t i j).mpr (.single ((direct_eq_directE hi hj lt).trans (by simp [directE, same])))

theorem before_longer {t t' : Array Event} (pre : t.toList <+: t'.toList) (h : HappensBefore t i j) :
    HappensBefore t' i j :=
  (hb_iff_transGen t' i j).mpr (transGen_of_extension pre ((hb_iff_transGen t i j).mp h))

theorem _root_.Kernel.AtOrBefore.longer {t t' : Array Event} (pre : t.toList <+: t'.toList) (h : AtOrBefore t i j) :
    AtOrBefore t' i j := h.imp id (before_longer pre)

theorem at_longer {t t' : Array Event} (pre : t.toList <+: t'.toList) (h : t[i]? = some e) :
    t'[i]? = some e := (getElem?_of_prefix pre (inside h)).trans h

theorem size_le {t t' : Array Event} (pre : t.toList <+: t'.toList) : t.size ≤ t'.size := by
  have := pre.length_le
  simpa using this

theorem use_of_access (h : e.kind = .access a) : e.kind.isUse = true := by rw [h]; rfl

/-! ## Places -/

theorem roots_eq (h : p.overlaps q = true) : p.root = q.root := by
  simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h.elim (fun h => h.1.symm) (fun h => h.1)

theorem covers_root (h : p.covers q = true) : q.root = p.root := by
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- A place that covers one overlaps what that one overlaps. -/
theorem overlaps_of_covers {w : Place} (h : w.covers p = true) (g : p.overlaps q = true) :
    w.overlaps q = true := by
  simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix] at h g ⊢
  rcases g with ⟨r, g⟩ | ⟨r, g⟩
  · exact .inl ⟨r.trans h.1, h.2.trans g⟩
  · rcases List.prefix_or_prefix_of_prefix h.2 g with s | s
    · exact .inl ⟨r.symm.trans h.1, s⟩
    · exact .inr ⟨h.1.symm.trans r, s⟩

/-! ## Conflicts -/

theorem conflict_of {t : Array Event} (hi : t[i]? = some e) (hj : t[j]? = some e')
    (ki : e.kind = .access a) (kj : e'.kind = .access a') (other : e.strand ≠ e'.strand)
    (over : a.place.overlaps a'.place = true) (writes : (a.writes || a'.writes) = true) :
    conflict t i j = true := by
  rw [conflict_eq_conflictE hi hj]
  unfold conflictE
  rw [ki, kj]
  simp only [Access.overlaps, over, writes, Bool.and_true, bne_iff_ne]
  exact other

theorem conflict_elim {t : Array Event} (h : conflict t i j = true) (hi : t[i]? = some e)
    (ki : e.kind = .access a) : ∃ e' a', t[j]? = some e' ∧ e'.kind = .access a' ∧
      e.strand ≠ e'.strand ∧ a.place.overlaps a'.place = true := by
  cases hj : t[j]? with
  | none =>
    obtain ⟨s, kind, x, b⟩ := e
    obtain rfl : kind = .access a := ki
    unfold conflict at h
    rw [hi, hj] at h
    cases h
  | some e' =>
    rw [conflict_eq_conflictE hi hj] at h
    unfold conflictE at h
    rw [ki] at h
    cases kj : e'.kind with
    | access a' =>
      rw [kj] at h
      simp only [Access.overlaps, Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨e', a', rfl, kj, h.1.1, h.1.2⟩
    | _ => rw [kj] at h; cases h

/-! ## The events of one step -/

/-- Every event of a step is made by the strand the step concerns at the
origin it runs in, or is the host's termination. #830 proves it
(`StepEvents.source`). -/
def EventsOwn {C P : Type} [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m n : Machine P) (src : StepSource), stepAt c env m src = some n → ∀ e ∈ stepEvents m n,
    (e.strand = src.concerns ∧ e.origin = m.originOf src.concerns) ∨ ∃ v, e.kind = .hostTermination v

theorem mem_events (low : m.trace.size ≤ i) (h : n.trace[i]? = some e) : e ∈ stepEvents m n := by
  unfold stepEvents
  apply List.mem_of_getElem? (i := i - m.trace.size)
  rw [List.getElem?_drop, Nat.add_sub_cancel' low, Array.getElem?_toList]
  exact h

theorem own_use (own : EventsOwn c env) (step : stepAt c env m₀ src = some m₁) (low : m₀.trace.size ≤ i)
    (hi : m₁.trace[i]? = some e) (use : e.kind.isUse = true) :
    e.strand = src.concerns ∧ e.origin = m₀.originOf src.concerns := by
  rcases own m₀ m₁ src step e (mem_events low hi) with h | ⟨v, h⟩
  · exact h
  · rw [h] at use
    cases use

/-! ## A step the statements speak of -/

/-- What `StepEstablishes` gives of the step from `m` to `m'`. -/
structure Turn (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q) (m m' : Machine P)
    (src : StepSource) : Prop where
  sound : SeparationSound J V den
  permitted : PermittedChoice J V env
  values : StartArgsAreValues c
  reach : Reaches c env (Machine.start c) m
  step : stepAt c env m src = some m'
  faithful : StepsFaithful c env J V den m'
  free : ¬ Race m.trace
  order : HandlesInOrder m

namespace Turn

theorem next (t : Turn c env J V den m m' src) : Reaches c env (Machine.start c) m' := t.reach.tail t.step

theorem pre (t : Turn c env J V den m m' src) : m.trace.toList <+: m'.trace.toList :=
  prefix_of_reaches t.reach (.step _ _ _ _ t.step (.refl _))

theorem before (t : Turn c env J V den m m' src) : StepsFaithful c env J V den m :=
  MemberRestriction.faithful ⟨t.reach, .step _ _ _ _ t.step (.refl _)⟩ t.faithful

theorem running (t : Turn c env J V den m m' src) : m.ended = none := by
  cases h : m.ended with
  | none => rfl
  | some v =>
    have none := endedTakesNoStep C P c env m src (by rw [h]; rfl)
    rw [t.step] at none
    cases none

end Turn

theorem StepOn.next {s : StepSource} (on : StepOn c env m m₀ m₁ s) (step : stepAt c env m src = some m') :
    StepOn c env m' m₀ m₁ s := ⟨on.before, on.step, on.after.tail step⟩

theorem StepOn.pre {s : StepSource} (on : StepOn c env m m₀ m₁ s) : m₁.trace.toList <+: m.trace.toList :=
  prefix_of_reaches (on.before.tail on.step) on.after

/-! ## The step form of the order on bindings -/

/-- Where two accesses to a binding conflict, each use of the step that made
the earlier happens before the later. `StepConflictsOrdered` states this for
the leading uses; for a binding it holds of every use, since the uses of one
step have one strand and one origin, and the later access is ordered after the
earlier one for those two. -/
theorem binding_use (own : EventsOwn c env) (strands : StrandsOrdered) (isolated : StartedStrandIsolated)
    (separates : PermissionSeparates) (sound : SeparationSound J V den) (permitted : PermittedChoice J V env)
    (values : StartArgsAreValues c) (reach : Reaches c env (Machine.start c) m)
    (faithful : StepsFaithful c env J V den m) {s : StepSource} (on : StepOn c env m m₀ m₁ s)
    {act : ActId} {name : String} (li : m₀.trace.size ≤ i) (hi : m₁.trace[i]? = some e)
    (ki : e.kind = .access a) (root : a.place.root = .binding act name) (lt : i < j)
    (clash : conflict m.trace i j = true) (lk : m₀.trace.size ≤ k) (hk : m₁.trace[k]? = some d)
    (use : d.kind.isUse = true) : HappensBefore m.trace k j := by
  have hi' := at_longer (StepOn.pre on) hi
  have hk' := at_longer (StepOn.pre on) hk
  obtain ⟨e', a', hj, kj, other, over⟩ := conflict_elim clash hi' ki
  have root' : a'.place.root = .binding act name := (roots_eq over).symm.trans root
  obtain ⟨si, oi⟩ := own_use own on.step li hi (use_of_access ki)
  obtain ⟨sk, ok⟩ := own_use own on.step lk hk use
  have later : m₁.trace.size ≤ j := Nat.le_of_not_lt fun less =>
    other (si.trans (own_use own on.step (by omega)
      ((getElem?_of_prefix (StepOn.pre on) less).symm.trans hj) (use_of_access kj)).1.symm)
  have less : k < j := Nat.lt_of_lt_of_le (inside hk) later
  -- An access to a binding is no release of an object.
  have program (x : Nat) (b : Event) (r : Access) (hx : m.trace[x]? = some b) (kx : b.kind = .access r)
      (at' : r.place.root = .binding act name) : m.objectReleaseAt x = false := by
    obtain ⟨s, kind, o, h⟩ := b
    obtain rfl : kind = .access r := kx
    obtain ⟨way, at_, _, _⟩ := r
    have at_eq : at_.root = .binding act name := at'
    unfold Machine.objectReleaseAt
    rw [hx]
    split
    · next eq =>
      cases eq
      simp [Machine.cleanupObject?, at_eq]
    · rfl
  rcases strands C P c env m reach k j d e' less hk' hj use (use_of_access kj) with
    before | ⟨x, ne, context, apart⟩ | apart
  · exact before
  · have one := isolated C P c env m values reach faithful.stayLocal x e a act.1 act.2 name ne context
      (mem_trace hi') ki root
    have two := isolated C P c env m values reach faithful.stayLocal x e' a' act.1 act.2 name ne context
      (mem_trace hj) kj root'
    rw [sk, ← si] at apart
    exact absurd (one.trans two.symm) apart
  · rw [ok, ← oi] at apart
    have none := separates C P Q c env J V den m sound permitted reach faithful.covered faithful.sites i j e e'
      hi' hj apart (program i e a hi' ki root) (program j e' a' hj kj root')
    rw [clash] at none
    cases none

/-! ## The strands that exist along an execution -/

/-- What a machine keeps of the strands of an earlier one: no strand appears
under an origin already reserved, and each strand stays a member or a
context. -/
structure Kept (u n : Machine P) : Prop where
  growth : Growth u n
  member : ∀ t y, u.strand? t = some y → ∃ z, n.strand? t = some z ∧ z.member = y.member

theorem kept_step (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n) :
    Kept u n := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have rel := FrameStep.stepAt_rel inv step
  constructor
  · rcases StrandOrigins.moved inv (StrandOrigins.everyone reach) step with rfl | ⟨_, _, look, moved⟩
    · have look (t : StrandId) : n.strand? t = u.strand? t := by
        unfold Machine.strand?
        rw [HeldLive.terminateStrands step]
      exact ⟨fun y => (rel.grow y).1, fun y => (rel.grow y).2, fun t ⟨y, hy⟩ => ⟨y, (look t).trans hy⟩,
        fun t _ ⟨y, hy⟩ => ⟨y, (look t).symm.trans hy⟩⟩
    · exact moved.growth rel look
  · intro t y look
    rcases HeldLive.stepRecords step with ⟨x, X, here, _, next, follows, _⟩ | same
    · by_cases eq : t = src.concerns
      · subst eq
        cases Option.some.inj (look.symm.trans here)
        exact ⟨X, next, follows.same.member⟩
      · refine ⟨y, Classical.byContradiction fun changed => ?_, rfl⟩
        have none := (rel.strands t eq fun same => changed (same.trans look)).1
        rw [look] at none
        cases none
    · refine ⟨y, ?_, rfl⟩
      unfold Machine.strand? at look ⊢
      rw [same]
      exact look

theorem kept (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) : Kept u n := by
  induction path with
  | refl =>
    exact ⟨⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ h => h, fun _ _ h => h⟩,
      fun _ y look => ⟨y, look, rfl⟩⟩
  | step a b d src first _ ih =>
    have g := kept_step reach first
    have more := ih (reach.tail first)
    refine ⟨⟨fun y => Nat.le_trans (g.growth.numbers y) (more.growth.numbers y),
      fun y => Nat.le_trans (g.growth.started y) (more.growth.started y),
      fun t h => more.growth.present t (g.growth.present t h),
      fun t res h => g.growth.old t res (more.growth.old t (g.growth.reserved res) h)⟩, ?_⟩
    intro t y look
    obtain ⟨z, hz, one⟩ := g.member t y look
    obtain ⟨w, hw, two⟩ := more.member t z hz
    exact ⟨w, hw, two.trans one⟩

/-- A member of a taken site is a strand that is a member. -/
theorem taken_member (reach : Reaches c env (Machine.start c) m) :
    ∀ y k, (y, k) ∈ m.members → k.taken = true → ∃ st, m.strand? y = some st ∧ st.member = true := by
  refine reaches_invariant
    (fun x => ∀ y k, (y, k) ∈ x.members → k.taken = true → ∃ st, x.strand? y = some st ∧ st.member = true)
    ?_ ?_ reach
  · intro y k mem
    simp [Machine.start] at mem
  · intro a b src before ih step y k mem taken
    by_cases old : (y, k) ∈ a.members
    · obtain ⟨st, look, is⟩ := ih y k old taken
      obtain ⟨z, hz, same⟩ := (kept_step before step).member y st look
      exact ⟨z, hz, same.trans is⟩
    · obtain ⟨st, look, is, _⟩ := Birth.bornFrame before step mem old taken
      exact ⟨st, look, is⟩

/-! ## The read of a guard -/

/-- A strand in an atomic statement at an earlier machine `m₀` runs under no
member of a taken site, then or later. -/
theorem statement_alone (t : Turn c env J V den m m' src) (reach : Reaches c env (Machine.start c) m₀)
    (path : Reaches c env m₀ m) {s : StrandId} {st : Strand P} {target : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : P} (look : m₀.strand? s = some st)
    (mode : st.mode = .atomic target h seen next) {y : StrandId} {key : MemberKey}
    (mem : (y, key) ∈ m'.members) (taken : key.taken = true) : ¬ y <+: m₀.originOf s := by
  intro under
  have faith := t.before
  have openEnd := t.running
  have steps : Lineage.Preserves c env m := by
    apply Lineage.preservesOfRows faith.stayLocal openEnd
    intro u v x turn mode pending run
    exact turn.row faith.stayLocal faith.sites t.permitted (Lineage.controls c env openEnd) mode pending run
  have state := steps.state ⟨reach, path⟩
  have sound := state.get look
  have origin : m₀.originOf s = st.origin := by simp [Machine.originOf, look]
  rw [origin] at under
  have grown := kept reach (path.tail t.step)
  obtain ⟨z, hz, is⟩ := taken_member t.next y key mem taken
  have here : Present m₀ y := grown.growth.old y (sound.owner.used.above under) ⟨z, hz⟩
  obtain ⟨x, hx, no⟩ := state.contexts st (lookupSelf look) (sound.atomic _ _ _ _ mode).1 y here
    (sound.owner.longest y here under)
  obtain ⟨w, hw, same⟩ := grown.member y x hx
  cases Option.some.inj (hz.symm.trans hw)
  rw [is, no] at same
  cases same

/-- The read of a guard's word happens before a later access to a binding the
guard's frame selected then. -/
theorem guard_then (own : EventsOwn c env) (strands : StrandsOrdered) (isolated : StartedStrandIsolated)
    (t : Turn c env J V den m m' src) {act : ActId} {name : String} (root : p.root = .binding act name)
    (w : BeforeGuardRead c env m o p i) (new : m.trace.size ≤ j) (hj : m'.trace[j]? = some e')
    (kj : e'.kind = .access a') (over : p.overlaps a'.place = true) : HappensBefore m'.trace i j := by
  obtain ⟨m₀, m₁, s, st, f, callers, target, h, seen, next, q, k, e, on, look, mode, _, frames, _, _,
    held, selects, low, hk, use, before⟩ := w
  have hk' := at_longer t.pre (at_longer (StepOn.pre on) hk)
  have less : k < j := Nat.lt_of_lt_of_le (inside (at_longer (StepOn.pre on) hk)) new
  refine (before.longer t.pre).to ?_
  obtain ⟨sk, ok⟩ := own_use own on.step low hk use
  have path : Reaches c env m₀ m := .step _ _ _ _ on.step on.after
  have grown := kept on.before (path.tail t.step)
  have inv := FrameStep.inv_reaches on.before (FrameStep.inv_start c)
  have every := StrandOrigins.everyone on.before s st look
  have owner := every.origin inv look
  have origin : m₀.originOf s = f.origin := by simp [Machine.originOf, look, Strand.origin, frames]
  have home : f.act.1 = f.origin := every.homed f (by rw [frames]; exact List.mem_cons_self)
  rw [origin] at owner
  rcases strands C P c env m' t.next k j e e' less hk' hj use (use_of_access kj) with
    first | ⟨x, ne, context, apart⟩ | ⟨key, _, ⟨y, under, mem⟩, _, taken, _⟩
  · exact first
  · exfalso
    apply apart
    have reader : e.strand = s := sk
    have later := isolated C P c env m' t.values t.next t.faithful.stayLocal x e' a' act.1 act.2 name ne context
      (mem_trace hj) kj ((roots_eq over).symm.trans root)
    rw [reader, later]
    obtain ⟨z, hz, no⟩ := context
    -- A context that is there later was there already if its id is reserved.
    have back (res : Reserved m₀ x) : IsContext m₀ x := by
      obtain ⟨y, hy⟩ := grown.growth.old x res ⟨z, hz⟩
      obtain ⟨w, hw, same⟩ := grown.member x y hy
      cases Option.some.inj (hz.symm.trans hw)
      exact ⟨y, hy, same.symm.trans no⟩
    have strand : x <+: s ↔ x <+: f.origin := by
      refine ⟨fun h => chain h owner.under, fun h => ?_⟩
      obtain ⟨y, hy, _⟩ := back (owner.used.above h)
      exact owner.longest x ⟨y, hy⟩ h
    refine strand.trans ?_
    rcases selects with ⟨name', eq⟩ | ⟨name', v, r, stored, listed, covers⟩
    · cases root.symm.trans eq
      rw [home]
    · have rows := MemberRestriction.localRows (path.tail t.step) t.faithful.stayLocal
      have target : r.root = .binding act name := (covers_root covers).symm.trans root
      -- The binding exists, since it holds a handle.
      have lives : act ∈ m₀.store.acts := by
        refine inv.bound act name ?_
        cases there : m₀.store.root? (.binding act name) with
        | some _ => rfl
        | none =>
          have none := FrameStep.get?_of_root?_none (q := p) (by rw [root]; exact there)
          have value : m₀.store.get? p = some (.owned (.handle o)) := of_decide_eq_true held
          rw [none] at value
          cases value
      have same (context : IsContext m₀ x) : x <+: f.origin ↔ x <+: act.1 := by
        rw [← home]
        exact (referencesStayInContext C P c env m₀ t.values on.before rows x ne context).1 f.act name' v stored
          r (List.mem_append_left _ listed) act name target
      exact ⟨fun h => (same (back (owner.used.above h))).mp h,
        fun h => (same (back ((inv.acts act lives).2.above h))).mpr h⟩
  · rw [ok] at under
    exact absurd under (statement_alone t on.before path look mode mem taken)

/-! ## From a witness to a later access -/

/-- Whether a place is under a binding or a shared object's state, the two
kinds of place whose handle a later step can replace. -/
def Changeable (p : Place) : Prop := (∃ act name, p.root = .binding act name) ∨ ∃ t, p.root = .state t

/-- An event before a leading use of a step that accessed a place happens
before a later access that conflicts with the first, or that the same strand
makes. -/
theorem access_then (own : EventsOwn c env) (strands : StrandsOrdered) (isolated : StartedStrandIsolated)
    (separates : PermissionSeparates) (uses : StatementUsesOrdered) (t : Turn c env J V den m m' src)
    {by' : Access → Prop} (changeable : Changeable p) (w : BeforeAccessOf c env m by' p i)
    (new : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') (kj : e'.kind = .access a')
    (over : p.overlaps a'.place = true) (writes : ∀ a, by' a → (a.writes || a'.writes) = true) :
    HappensBefore m'.trace i j := by
  obtain ⟨m₀, m₁, s, l, k, e, a, on, low, hl, kl, is, covers, lead, before⟩ := w
  have lead' := lead
  obtain ⟨lowk, d, hk, use, _⟩ := lead'
  have on' := StepOn.next on t.step
  have hl' := at_longer (StepOn.pre on') hl
  have hk' := at_longer (StepOn.pre on') hk
  have lj : l < j := Nat.lt_of_lt_of_le (inside (at_longer (StepOn.pre on) hl)) new
  have kj' : k < j := Nat.lt_of_lt_of_le (inside (at_longer (StepOn.pre on) hk)) new
  refine (before.longer t.pre).to ?_
  have one : d.strand = e.strand :=
    (own_use own on.step lowk hk use).1.trans (own_use own on.step low hl (use_of_access kl)).1.symm
  by_cases same : e.strand = e'.strand
  · exact before_strand hk' hj kj' (one.trans same)
  · have clash : conflict m'.trace l j = true :=
      conflict_of hl' hj kl kj same (overlaps_of_covers covers over) (writes a is)
    have root := covers_root covers
    rcases changeable with ⟨act, name, eq⟩ | ⟨o, eq⟩
    · exact binding_use own strands isolated separates t.sound t.permitted t.values t.next t.faithful on' low hl kl
        (root.symm.trans eq) lj clash lowk hk use
    · refine (uses C P Q c env J V den m m' src t.sound t.permitted t.values t.reach t.step t.faithful t.free
        t.order).2 m₀ m₁ s l j k e a on' low hl kl ?_ lj new clash lead
      rw [← root, eq]
      trivial

/-- An event before a use the starter of an activation made by the step that
began it happens before a later access to a binding of the activation. -/
theorem activation_then (activations : ActivationsOrdered) (t : Turn c env J V den m m' src) {act : ActId}
    {name : String} (w : BeforeActivation c env m act i) (new : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e') (kj : e'.kind = .access a') (root : a'.place.root = .binding act name) :
    HappensBefore m'.trace i j := by
  obtain ⟨m₀, m₁, s, k, e, on, absent, begun, hk, strand, use, before⟩ := w
  have less : k < j := Nat.lt_of_lt_of_le (inside (at_longer (StepOn.pre on) hk)) new
  exact (before.longer t.pre).to
    (activations C P Q c env J V den m₀ m₁ m' s act t.sound t.permitted t.values on.before on.step
      (on.after.tail t.step) t.faithful absent begun k j e e' a' name less (inside hk)
      (at_longer t.pre (at_longer (StepOn.pre on) hk)) hj strand use kj root)

/-- What is settled for a place under a binding or a state happens before each
access a later step makes over the place, a read included. -/
theorem settled_then (own : EventsOwn c env) (strands : StrandsOrdered) (activations : ActivationsOrdered)
    (isolated : StartedStrandIsolated) (separates : PermissionSeparates) (uses : StatementUsesOrdered)
    (t : Turn c env J V den m m' src) (changeable : Changeable p) (w : SettledFor c env m i (.place p))
    (new : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') (kj : e'.kind = .access a')
    (over : p.overlaps a'.place = true) : HappensBefore m'.trace i j := by
  have direct (w : BeforeAccessOf c env m (·.writes = true) p i) : HappensBefore m'.trace i j :=
    access_then own strands isolated separates uses t changeable w new hj kj over fun a h => by rw [h]; rfl
  rcases changeable with ⟨act, name, eq⟩ | ⟨o, eq⟩
  · simp only [SettledFor, eq] at w
    rcases w with w | w
    · exact direct w
    · exact activation_then activations t w new hj kj ((roots_eq over).symm.trans eq)
  · simp only [SettledFor, eq] at w
    exact direct w

/-- What is seen at a place under a binding or a state happens before each
write or consumption a later step makes over the place. -/
theorem seen_then (own : EventsOwn c env) (strands : StrandsOrdered) (activations : ActivationsOrdered)
    (isolated : StartedStrandIsolated) (separates : PermissionSeparates) (uses : StatementUsesOrdered)
    (t : Turn c env J V den m m' src) (changeable : Changeable p) (w : SeenAt c env m o i (.place p))
    (new : m.trace.size ≤ j) (hj : m'.trace[j]? = some e') (kj : e'.kind = .access a')
    (over : p.overlaps a'.place = true) (writes : a'.writes = true) : HappensBefore m'.trace i j := by
  have direct (w : BeforeAccessOf c env m (fun _ => True) p i) : HappensBefore m'.trace i j :=
    access_then own strands isolated separates uses t changeable w new hj kj over fun a _ => by
      rw [writes, Bool.or_true]
  rcases changeable with ⟨act, name, eq⟩ | ⟨o', eq⟩
  · simp only [SeenAt, eq] at w
    rcases w with w | w | w
    · exact direct w
    · exact activation_then activations t w new hj kj ((roots_eq over).symm.trans eq)
    · exact guard_then own strands isolated t eq w new hj kj over
  · simp only [SeenAt, eq] at w
    exact direct w

end HandleOrder
end Kernel
