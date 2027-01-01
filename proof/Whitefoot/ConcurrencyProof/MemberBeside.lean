module

public import Whitefoot.ConcurrencyProof.StrandOrder
public import Whitefoot.ConcurrencyProof.MemberSteps

/-!
# Where the strand of a step outside a member stands (#1958)

The two strands of a `MemberPair` have both not completed, and neither is above
the other: a strand that steps has joined every member it started, and the
starter of the member's site is excluded. So the climb from each
(`StrandOrder.Under`) ends at two contexts, one of which contains one strand
and not the other, or passes through two siblings at a taken site
(`separated`).

What separates them at the machine of the first step still does after the
second, so the accesses of two steps in turn to bindings and named constants
overlap only as reads (`bindingsInTurn`): `StartedStrandIsolated` and
`PermissionSeparates` exclude the rest, as in `StrandOrder.bindingsOrdered`.
-/

@[expose] public section


namespace Kernel
namespace MemberBeside

open Lineage HeldLive StrandTrace StrandOrder

variable {C P : Type} [Code C P] {c : C} {env : Env} {u m n m₁ m₂ : Machine P}
  {src src' : StepSource} {s t v w z : StrandId} {st x y : Strand P} {k : MemberKey}

/-! ## Two strands that have not completed -/

/-- Every strand under a completed one has completed. -/
theorem doneBelow (log : Log m) (h : Under m w t) (look : m.strand? w = some st)
    (done : st.completed = true) : ∀ y, m.strand? t = some y → y.completed = true := by
  induction h with
  | self =>
    intro y hy
    cases Option.some.inj (hy.symm.trans look)
    exact done
  | @member t y hy is _ ih =>
    intro z hz
    cases Option.some.inj (hz.symm.trans hy)
    obtain ⟨_, _, b⟩ := log.begun t y hy (log.apart hy is).2.1
    rcases b.span is with ⟨⟨p, hp, active, _⟩, _⟩ | ⟨completed, _⟩
    · have := ih p hp
      rw [active] at this
      cases this
    · exact completed

/-- A context contains one of the two strands and not the other, or the two are
at or below two siblings at a taken site. -/
def Separated (m : Machine P) (s t : StrandId) : Prop :=
  (∃ x, x ≠ [] ∧ IsContext m x ∧ ¬ (x <+: s ↔ x <+: t)) ∨
    ∃ w v, Siblings m w v ∧ w <+: s ∧ v <+: t

theorem Separated.symm (h : Separated m s t) : Separated m t s := by
  rcases h with ⟨x, ne, context, sep⟩ | ⟨w, v, siblings, pre, pre'⟩
  · exact .inl ⟨x, ne, context, fun iff => sep iff.symm⟩
  · exact .inr ⟨v, w, siblings_symm siblings, pre', pre⟩

/-- The later of two members of one starter, started while the earlier has not
completed, is its sibling. -/
theorem siblingsOf {st' : Strand P} {w' : StrandId} {i j : Nat} {e e' : Event} (ne : w ≠ w')
    (is : st.member = true) (busy : st.completed = false) (is' : st'.member = true)
    (starter : st.starter = st'.starter) (b : Begin m w st i e) (b' : Begin m w' st' j e')
    (lt : i < j) : Siblings m w' w := by
  have own : e'.strand = st.starter := (b'.starter is').trans starter.symm
  rcases after is b lt b'.here own with beside | ⟨done, _⟩
  · rcases beside.2 w' b'.kind with eq | siblings
    · exact absurd eq.symm ne
    · exact siblings
  · rw [done] at busy
    cases busy

/-- Two strands with a record, neither above the other, that are separated. -/
structure Sides (m : Machine P) (s t : StrandId) : Prop where
  apart : Separated m s t
  down : ¬ Under m s t
  up : ¬ Under m t s
  left : ∃ x, m.strand? s = some x
  right : ∃ y, m.strand? t = some y

theorem Sides.symm (h : Sides m s t) : Sides m t s := ⟨h.apart.symm, h.up, h.down, h.right, h.left⟩

/-- Two strands that have not completed, neither above the other, are
separated. -/
theorem sides (log : Log m) (hs : m.strand? s = some x) (active : x.completed = false)
    (ht : m.strand? t = some y) (active' : y.completed = false) (no : ¬ Under m s t)
    (no' : ¬ Under m t s) : Sides m s t := by
  refine ⟨?_, no, no', ⟨x, hs⟩, ⟨y, ht⟩⟩
  obtain ⟨d, context, above⟩ := top log _ s (Nat.le_refl _) ⟨x, hs⟩
  obtain ⟨d', context', above'⟩ := top log _ t (Nat.le_refl _) ⟨y, ht⟩
  by_cases one : d = d'
  · subst one
    rcases above.fork above' with down | up |
      ⟨w, w', st, st', ne, look, is, look', is', starter, under, under'⟩
    · exact absurd down no
    · exact absurd up no'
    · have busy : st.completed = false := by
        cases done : st.completed with
        | false => rfl
        | true =>
          rw [doneBelow log under look done x hs] at active
          cases active
      have busy' : st'.completed = false := by
        cases done : st'.completed with
        | false => rfl
        | true =>
          rw [doneBelow log under' look' done y ht] at active'
          cases active'
      obtain ⟨i, e, b⟩ := log.begun w st look (log.apart look is).2.1
      obtain ⟨j, e', b'⟩ := log.begun w' st' look' (log.apart look' is').2.1
      rcases Nat.lt_trichotomy i j with less | rfl | more
      · exact .inr ⟨w, w', siblings_symm (siblingsOf ne is busy is' starter b b' less),
          under.pre log, under'.pre log⟩
      · cases Option.some.inj (b.here.symm.trans b'.here)
        have eq := b.kind.symm.trans b'.kind
        cases eq
        exact absurd rfl ne
      · exact .inr ⟨w, w', siblingsOf (Ne.symm ne) is' busy' is starter.symm b' b more,
          under.pre log, under'.pre log⟩
  · left
    by_cases pre : d <+: t
    · refine ⟨d', ?_, context', fun iff => ?_⟩
      · rintro rfl
        exact one (equal (above'.above log context pre) (Nat.zero_le _))
      · exact one (equal (above'.above log context pre)
          (lengthLe (above.above log context' (iff.mpr (above'.pre log)))))
    · refine ⟨d, ?_, context, fun iff => pre (iff.mp (above.pre log))⟩
      rintro rfl
      exact pre ⟨_, List.nil_append _⟩

/-! ## What a step and a cleanup keep -/

/-- Under a strand that steps, only that strand has not completed: it steps
once each member it started has. -/
theorem noneBelow (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (live : src ≠ .terminate) (under : Under u src.concerns t) (look : u.strand? t = some y)
    (active : y.completed = false) : t = src.concerns := by
  have log := logged reach
  obtain ⟨_, _, mv⟩ := moves reach step live
  rcases under.child with eq | ⟨w, st, hw, is, starter, below⟩
  · exact eq
  · exfalso
    have done : st.completed = true := by
      obtain ⟨_, _, b⟩ := log.begun w st hw (log.apart hw is).2.1
      rcases b.span is with ⟨⟨p, hp, _, pending, joins⟩, _⟩ | ⟨done, _⟩
      · rw [starter] at hp
        exact (joinsFirst mv.record step live hp pending joins).1 st hw
      · exact done
    rw [doneBelow log below hw done y look] at active
    cases active

/-- What the steps from `u` to `n` keep: each strand with what it was started
with, completed once it has, each member's key, and the trace. -/
structure Keeps (u n : Machine P) : Prop where
  records : ∀ t y, u.strand? t = some y →
    ∃ y', n.strand? t = some y' ∧ HeldLive.Same y y' ∧ (y'.completed = false → y.completed = false)
  members : ∀ p ∈ u.members, p ∈ n.members
  trace : u.trace.toList <+: n.trace.toList

theorem Keeps.refl (u : Machine P) : Keeps u u :=
  ⟨fun _ y hy => ⟨y, hy, HeldLive.Same.refl y, id⟩, fun _ h => h, List.prefix_refl _⟩

theorem Keeps.trans (f : Keeps u m) (g : Keeps m n) : Keeps u n := by
  refine ⟨fun t y hy => ?_, fun p h => g.members p (f.members p h), f.trace.trans g.trace⟩
  obtain ⟨y', hy', same, back⟩ := f.records t y hy
  obtain ⟨y'', hy'', same', back'⟩ := g.records t y' hy'
  exact ⟨y'', hy'', ⟨same'.id.trans same.id, same'.member.trans same.member,
    same'.starter.trans same.starter, same'.within.trans same.within,
    same'.readOnly.trans same.readOnly, same'.redirect.trans same.redirect⟩, fun h => back (back' h)⟩

theorem keepsStep (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (live : src ≠ .terminate) : Keeps u n := by
  obtain ⟨x, X, mv⟩ := moves reach step live
  refine ⟨fun t y hy => ?_, mv.adds.members, mv.adds.trace⟩
  by_cases eq : t = src.concerns
  · subst eq
    cases Option.some.inj (hy.symm.trans mv.before)
    exact ⟨X, mv.here, mv.same, fun _ => mv.adds.active _ _ rfl hy⟩
  · exact ⟨y, mv.adds.kept _ _ eq hy, HeldLive.Same.refl y, id⟩

theorem keepsCleanup {who : StrandId → Prop} (path : CleanupReaches c env who u n) :
    Reaches c env.unordered (Machine.start c) u → Keeps u n := by
  induction path with
  | refl m => exact fun _ => .refl m
  | step a b d s _ _ step _ ih =>
    exact fun reach => (keepsStep reach step (by intro h; cases h)).trans (ih (reach.tail step))

/-- The cleanup a strand owes leaves every other strand's record. -/
theorem cleanupSpares (path : CleanupReaches c env (· = t) u n) :
    Reaches c env.unordered (Machine.start c) u → w ≠ t → u.strand? w = some st →
      n.strand? w = some st := by
  induction path with
  | refl m => exact fun _ _ h => h
  | step a b d s own _ step _ ih =>
    intro reach ne look
    obtain ⟨_, _, mv⟩ := moves reach step (by intro h; cases h)
    have own : s = t := own
    exact ih (reach.tail step) ne (mv.adds.kept _ _ (fun eq => ne (Eq.trans eq own)) look)

/-- A strand there after its own cleanup was there before it. -/
theorem cleanupFound (path : CleanupReaches c env (· = t) u n)
    (reach : Reaches c env.unordered (Machine.start c) u) (here : n.strand? t = some y) :
    ∃ y', u.strand? t = some y' := by
  cases path with
  | refl => exact ⟨y, here⟩
  | step _ b _ s own _ step _ =>
    have own : s = t := own
    subst own
    obtain ⟨x, _, mv⟩ := moves reach step (by intro h; cases h)
    exact ⟨x, mv.before⟩

theorem Separated.carry (h : Separated u s t) (keeps : Keeps u n) : Separated n s t := by
  rcases h with ⟨x, ne, ⟨y, hy, no⟩, sep⟩ | ⟨w, v, ⟨k, k', hk, hk', rest⟩, pre, pre'⟩
  · obtain ⟨y', hy', same, _⟩ := keeps.records _ _ hy
    exact .inl ⟨x, ne, ⟨y', hy', same.member.trans no⟩, sep⟩
  · exact .inr ⟨w, v, ⟨k, k', keeps.members _ hk, keeps.members _ hk', rest⟩, pre, pre'⟩

/-! ## The strands of two steps -/

theorem separatedTogether (reach : Reaches c env (Machine.start c) m)
    (first : stepAt c env m src = some m₁) (live : src ≠ .terminate)
    (second : stepAt c env m src' = some m₂) (live' : src' ≠ .terminate)
    (ne : src.concerns ≠ src'.concerns) : Sides m src.concerns src'.concerns := by
  obtain ⟨_, _, mv⟩ := moves reach first live
  obtain ⟨_, _, mv'⟩ := moves reach second live'
  have active := mv.adds.active _ _ rfl mv.before
  have active' := mv'.adds.active _ _ rfl mv'.before
  exact sides (logged reach) mv.before active mv'.before active'
    (fun down => ne (noneBelow reach first live down mv'.before active').symm)
    (fun up => ne (noneBelow reach second live' up mv.before active))

/-- Of two steps in turn, the first of which is not by a member that the
strand of the second started. -/
theorem separatedInTurn (reach : Reaches c env.unordered (Machine.start c) m)
    (first : stepAt c env.unordered m src = some m₁) (live : src ≠ .terminate)
    (path : CleanupReaches c env (· = src'.concerns) m₁ n)
    (second : stepAt c env.unordered n src' = some m₂) (live' : src' ≠ .terminate)
    (ne : src.concerns ≠ src'.concerns) (here : m.strand? src'.concerns = some y)
    (starter : ∀ x, m.strand? src.concerns = some x → x.member = true → x.starter ≠ src'.concerns) :
    Sides m src.concerns src'.concerns := by
  have log := logged reach
  have reach₁ := reach.tail first
  have reachN := reaches_append reach₁ path.reaches
  obtain ⟨x, _, mv⟩ := moves reach first live
  obtain ⟨_, _, mv'⟩ := moves reachN second live'
  have keeps := (keepsStep reach first live).trans (keepsCleanup path reach₁)
  have active : x.completed = false := mv.adds.active _ _ rfl mv.before
  have active' : y.completed = false := by
    obtain ⟨_, hy', _, back⟩ := keeps.records _ _ here
    exact back (mv'.adds.active _ _ rfl hy')
  refine sides log mv.before active here active'
    (fun down => ne (noneBelow reach first live down here active').symm) (fun up => ?_)
  rcases up.child with eq | ⟨w, st, hw, is, own, below⟩
  · exact ne eq
  · have busy : st.completed = false := by
      cases done : st.completed with
      | false => rfl
      | true =>
        rw [doneBelow log below hw done x mv.before] at active
        cases active
    have other : w ≠ src.concerns := by
      intro eq
      rw [eq] at hw
      exact starter st hw is own
    have apart : w ≠ src'.concerns := fun eq => (log.apart hw is).1 (own.trans eq.symm)
    have later := cleanupSpares path reach₁ apart (mv.adds.kept _ _ other hw)
    have under : Under n src'.concerns w := .member later is (by rw [own]; exact .self)
    exact apart (noneBelow reachN second live' under later busy)

/-! ## The strands of a pair -/

section
variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
  {a b : DrainedLabel}

theorem ownerOf (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some x) :
    Owner m s (m.originOf s) :=
  (StrandOrigins.everyone reach s x look).origin (FrameStep.inv_reaches reach (FrameStep.inv_start c)) look

theorem stateAt (faithful : StepsFaithful c env J V den m) (permitted : PermittedChoice J V env)
    (reach : Reaches c env (Machine.start c) m) (running : m.ended = none) : Lineage.State c env m m := by
  have keeps : Preserves c env m := by
    apply preservesOfRows faithful.stayLocal running
    intro a b t turn mode pending run
    exact turn.row faithful.stayLocal faithful.sites permitted (Lineage.controls c env running) mode pending run
  exact keeps.state ⟨reach, .refl _⟩

theorem stateOf (facts : MemberFacts c env J V den T m) (running : m.ended = none) :
    Lineage.State c env m m := stateAt facts.faithful facts.permitted facts.reached running

/-- The starter of a taken member that has not completed still runs in the
origin of the member's site. -/
theorem starterOrigin (state : Lineage.State c env m m) (mem : (z, k) ∈ m.members)
    (taken : k.taken = true) (look : m.strand? z = some st) (busy : st.completed = false) :
    m.originOf st.starter = k.origin := by
  have id := foundId look
  subst id
  obtain ⟨b, occurs, starts, _, parent, ids, wait⟩ := state.launch st look busy k ⟨mem, taken⟩
  obtain ⟨_, _, _, _, ⟨fs, frames⟩, _⟩ := occurs
  rw [starts.1, wait.starter]
  simp only [Machine.originOf, wait.lookup, Strand.origin, wait.frames, frames]

/-- The strands of a member's step and of a step outside the member that the
site's starter does not take are two, and are separated. -/
theorem separated (state : Lineage.State c env.unordered m m) (pair : MemberPair c env m a b) :
    a.source.concerns ≠ b.source.concerns ∧ Sides m a.source.concerns b.source.concerns := by
  obtain ⟨reach, _, ⟨z, k, st, mem, taken, look, busy, inside, outside, notStarter⟩, placed⟩ := pair
  have log := logged reach
  have ne : a.source.concerns ≠ b.source.concerns := fun eq => outside (eq ▸ inside)
  refine ⟨ne, ?_⟩
  rcases placed with ⟨m₁, m₂, first, second⟩ | ⟨m₁, n, m₂, first, path, second⟩ |
    ⟨m₁, n, m₂, first, path, second⟩
  · exact separatedTogether reach first.step first.strand second.step second.strand ne
  · have reach₁ := reach.tail first.step
    have reachN := reaches_append reach₁ path.reaches
    obtain ⟨_, _, mv⟩ := moves reach first.step first.strand
    obtain ⟨_, _, mv'⟩ := moves reachN second.step second.strand
    obtain ⟨_, later⟩ := cleanupFound path reach₁ mv'.before
    have here : ∃ y, m.strand? b.source.concerns = some y := by
      cases h : m.strand? b.source.concerns with
      | some y => exact ⟨y, rfl⟩
      | none =>
        obtain ⟨j, eq⟩ := StrandOrigins.started reach first.step first.strand (Ne.symm ne) h later
        have own : m.originOf b.source.concerns = b.source.concerns := by simp only [Machine.originOf, h]
        rw [own, eq] at outside
        exact absurd (chain inside ⟨[j], rfl⟩) outside
    obtain ⟨y, here⟩ := here
    refine separatedInTurn reach first.step first.strand path second.step second.strand ne here
      (fun x hx is own => ?_)
    obtain ⟨o, j, eq, owner⟩ := log.parent hx is
    have above : z <+: o ++ [j] := by
      rw [← eq]
      exact (ownerOf reach hx).longest z ⟨st, look⟩ inside
    rcases lastChild above with sub | same
    · have up := owner.longest z ⟨st, look⟩ sub
      rw [own] at up
      exact outside (chain up (ownerOf reach here).under)
    · have whole : z = a.source.concerns := same.trans eq.symm
      rw [← whole] at hx
      cases Option.some.inj (hx.symm.trans look)
      have origin := starterOrigin state mem taken look busy
      rw [own] at origin
      exact notStarter origin
  · have reach₁ := reach.tail first.step
    have reachN := reaches_append reach₁ path.reaches
    obtain ⟨_, _, mv⟩ := moves reach first.step first.strand
    obtain ⟨_, _, mv'⟩ := moves reachN second.step second.strand
    obtain ⟨_, later⟩ := cleanupFound path reach₁ mv'.before
    have here : ∃ y, m.strand? a.source.concerns = some y := by
      cases h : m.strand? a.source.concerns with
      | some y => exact ⟨y, rfl⟩
      | none =>
        obtain ⟨j, eq⟩ := StrandOrigins.started reach first.step first.strand ne h later
        have own : m.originOf a.source.concerns = a.source.concerns := by simp only [Machine.originOf, h]
        rw [own, eq] at inside
        rcases lastChild inside with sub | same
        · exact absurd sub outside
        · rw [same.trans eq.symm, h] at look
          cases look
    obtain ⟨y, here⟩ := here
    refine (separatedInTurn reach first.step first.strand path second.step second.strand (Ne.symm ne) here
      (fun x hx is own => ?_)).symm
    obtain ⟨o, j, eq, owner⟩ := log.parent hx is
    have up := (ownerOf reach here).longest z ⟨st, look⟩ inside
    have under := owner.under
    rw [own] at under
    have down : z <+: b.source.concerns := by
      rw [eq]
      exact chain (chain up under) ⟨[j], rfl⟩
    exact outside (chain down (ownerOf reach hx).under)

/-! ## Accesses to bindings and named constants of two steps in turn -/

theorem noRelease {l : Nat} {d : Event} {b : Access} (hl : m.trace[l]? = some d) (hd : d.kind = .access b)
    (none : m.cleanupObject? b.place = none) : m.objectReleaseAt l = false := by
  obtain ⟨s, _, o, h⟩ := d
  cases hd
  unfold Machine.objectReleaseAt
  rw [hl]
  split
  · next eq =>
    cases eq
    simp only at none
    simp [none]
  · rfl

/-- Two events of one trace, made by strands under two siblings of a taken
site, overlap outside the value of a frozen object only as reads. -/
theorem siblingsApart (facts : MemberFacts c env J V den T m) {i j : Nat} {e e' : Event} {a a' : Access}
    (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e') (ne : e.strand ≠ e'.strand)
    (siblings : Siblings m w v) (pre : w <+: e.origin) (pre' : v <+: e'.origin)
    (kind : e.kind = .access a) (kind' : e'.kind = .access a') (still : m.objectReleaseAt i = false)
    (still' : m.objectReleaseAt j = false) (over : a.overlaps a' = true)
    (plain : a.place.root.isFrozen = false) : a.writes = false ∧ a'.writes = false := by
  obtain ⟨k, k', hk, hk', rest⟩ := siblings
  have none := permissionSeparates C P Q c env J V den m facts.separation facts.faithful.positions
    facts.permitted facts.reached
    facts.faithful.covered facts.faithful.sites facts.faithful.names i j e e' hi hj
    ⟨k, k', ⟨w, pre, hk⟩, ⟨v, pre', hk'⟩, rest⟩ still still'
    (fun b kb => by cases EvKind.access.inj (kind.symm.trans kb); exact plain)
  have clash : conflict m.trace i j =
      (e.strand != e'.strand && a.overlaps a' && (a.writes || a'.writes)) := by
    obtain ⟨_, _, _, _⟩ := e
    obtain ⟨_, _, _, _⟩ := e'
    cases kind
    cases kind'
    simp only [conflict, hi, hj]
  have two : (e.strand != e'.strand) = true := bne_iff_ne.mpr ne
  rw [none, over, two] at clash
  cases h : a.writes <;> cases h' : a'.writes <;> simp [h, h'] at clash ⊢

/-- Two events of one trace, made by separated strands, overlap at a binding
or a named constant only as reads. -/
theorem bindingsApart (facts : MemberFacts c env J V den T m) (sep : Separated m s t) (ne : s ≠ t)
    {e e' : Event} (he : e ∈ m.trace.toList) (he' : e' ∈ m.trace.toList) (es : e.strand = s)
    (et : e'.strand = t) (under : s <+: e.origin) (under' : t <+: e'.origin) {a a' : Access}
    (kind : e.kind = .access a) (kind' : e'.kind = .access a') (root : a.place.root.ofNoObject)
    (over : a.overlaps a' = true) : a.writes = false ∧ a'.writes = false := by
  obtain ⟨i, hi⟩ : ∃ i : Nat, m.trace[i]? = some e := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩
  obtain ⟨j, hj⟩ : ∃ j : Nat, m.trace[j]? = some e' := by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he'
    exact ⟨j, by rw [← Array.getElem?_toList]; exact hj⟩
  have same : a'.place.root = a.place.root := by
    simp only [Access.overlaps, Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at over
    rcases over with h | h
    · exact h.1
    · exact h.1.symm
  cases place : a.place.root with
  | binding act name =>
    rcases sep with ⟨x, nx, context, sep⟩ | ⟨w, v, ⟨k, k', hk, hk', rest⟩, pre, pre'⟩
    · have iso := startedStrandIsolated C P c env m facts.values facts.reached facts.faithful.stayLocal
        x e a act.1 act.2 name nx context he kind place
      have iso' := startedStrandIsolated C P c env m facts.values facts.reached facts.faithful.stayLocal
        x e' a' act.1 act.2 name nx context he' kind' (same.trans place)
      rw [es] at iso
      rw [et] at iso'
      exact absurd (iso.trans iso'.symm) sep
    · have program (l : Nat) (d : Event) (b : Access) (hl : m.trace[l]? = some d) (hd : d.kind = .access b)
          (at' : b.place.root = .binding act name) : m.objectReleaseAt l = false :=
        noRelease hl hd (by simp [Machine.cleanupObject?, at'])
      exact siblingsApart facts hi hj (by rw [es, et]; exact ne) ⟨k, k', hk, hk', rest⟩ (chain pre under)
        (chain pre' under') kind kind' (program i e a hi kind place)
        (program j e' a' hj kind' (same.trans place)) over (by rw [place]; rfl)
  | constant name =>
    constructor
    · cases h : a.writes with
      | false => rfl
      | true => exact absurd place (reaches_spares_constants facts.reached he kind h name)
    · cases h : a'.writes with
      | false => rfl
      | true => exact absurd (same.trans place) (reaches_spares_constants facts.reached he' kind' h name)
  | _ => rw [place] at root; exact root.elim

/-- The accesses of two steps in turn by separated strands overlap at a
binding or a named constant only as reads. -/
theorem bindingsInTurn (facts : MemberFacts c env.unordered J V den T m₂)
    (reach : Reaches c env.unordered (Machine.start c) m)
    (first : stepAt c env.unordered m src = some m₁) (live : src ≠ .terminate)
    (path : CleanupReaches c env (· = src'.concerns) m₁ n)
    (second : stepAt c env.unordered n src' = some m₂) (live' : src' ≠ .terminate)
    (ne : src.concerns ≠ src'.concerns) (sep : Separated m src.concerns src'.concerns)
    {e e' : Event} (he : e ∈ stepEvents m m₁) (he' : e' ∈ stepEvents n m₂) {a a' : Access}
    (kind : e.kind = .access a) (kind' : e'.kind = .access a') (root : a.place.root.ofNoObject)
    (over : a.overlaps a' = true) : a.writes = false ∧ a'.writes = false := by
  have reach₁ := reach.tail first
  have reachN := reaches_append reach₁ path.reaches
  have rest := (keepsCleanup path reach₁).trans (keepsStep reachN second live')
  have whole := (keepsStep reach first live).trans rest
  rcases StepEvents.source first he with ⟨es, eo, x, hx⟩ | ⟨_, v, other⟩
  · rcases StepEvents.source second he' with ⟨et, eo', y, hy⟩ | ⟨_, v, other⟩
    · exact bindingsApart facts (sep.carry whole) ne (rest.trace.subset (List.mem_of_mem_drop he))
        (List.mem_of_mem_drop he') es et (by rw [eo]; exact (ownerOf reach hx).under)
        (by rw [eo']; exact (ownerOf reachN hy).under) kind kind' root over
    · rw [kind'] at other
      cases other
  · rw [kind] at other
    cases other

end

end MemberBeside
end Kernel

namespace Kernel

namespace MemberTogether

open StrandTrace MemberBeside

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {v : StrandId}
  {e : Event} {a : Access}

/-- An access of a step, in the trace after it. -/
theorem accessHere (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) (he : e ∈ stepEvents m n) (kind : e.kind = .access a) :
    e ∈ n.trace.toList ∧ e.strand = src.concerns ∧ src.concerns <+: e.origin := by
  obtain ⟨_, _, mv⟩ := moves reach step live
  rcases StepEvents.source step he with ⟨es, eo, _⟩ | ⟨_, v, other⟩
  · exact ⟨List.mem_of_mem_drop he, es, by rw [eo]; exact (ownerOf reach mv.before).under⟩
  · rw [kind] at other
    cases other

end MemberTogether

end Kernel
